"""Nexora — Telegram Mini App idle game + bot, single-file Render bundle.

Everything is embedded in this file: game logic, i18n texts, payout queue,
Telegram bot polling, Mini App HTTP server and the webapp HTML/CSS/JS.
Python standard library only; no pip dependencies.

Environment (set in Render dashboard, never commit secrets):
  BOT_TOKEN            required in production (BotFather token)
  BOT_USERNAME         bot username without @, for invite links
  ADMIN_ID             numeric Telegram id that approves withdrawals (/admin)
  MINIAPP_URL          optional; defaults to RENDER_EXTERNAL_URL on Render
  RENDER_EXTERNAL_URL  provided automatically by Render
  PORT                 provided by Render; binds 0.0.0.0:$PORT
  BOT_NAME             display name, default "Nexora"
  DB_PATH              SQLite file, default nexora.db (ephemeral on free tier)
  BASE_RATE / MIN_WITHDRAWAL / STAR_PACKS   economy tuning
  AUTO_PAYOUT=1        enable automatic TON payout queue (needs operator
                       wallet env + implemented signer; otherwise withdrawals
                       stay pending for manual /admin review)
  DEV_MODE=1           local testing only (X-Dev-User-Id header); never prod

Run:  python app.py
"""

from __future__ import annotations

import hashlib
import hmac
import json
import os
import re
import sqlite3
import sys
import threading
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qsl, urlparse

# ============================ game logic ============================
DAY = 24 * 60 * 60


class GameError(Exception):
    """Raised for rule violations; ``code`` is a stable machine-readable key."""

    def __init__(self, code: str):
        super().__init__(code)
        self.code = code


@dataclass(frozen=True)
class Upgrade:
    """A timed income boost (separate from permanent robot level upgrades)."""

    id: str
    multiplier: float
    duration_seconds: float
    cost: float


DEFAULT_UPGRADES = (
    Upgrade("boost2_1d", multiplier=2.0, duration_seconds=1 * DAY, cost=0.005),
    Upgrade("boost3_3d", multiplier=3.0, duration_seconds=3 * DAY, cost=0.02),
    Upgrade("boost5_7d", multiplier=5.0, duration_seconds=7 * DAY, cost=0.1),
)


@dataclass
class Config:
    bot_name: str = "Nexora"
    base_rate_per_robot_day: float = 0.001  # virtual GRAM / robot / day
    max_robots: int = 10  # 1 starting robot + up to 9 from referrals
    min_withdrawal: float = 0.01
    withdrawal_fee: float = 0.001  # deducted from the requested amount
    wallet_lock_seconds: float = DAY
    upgrade_base_cost: float = 0.01  # cost of level 1 -> 2, doubles per level
    upgrade_cost_growth: float = 2.0
    upgrade_rate_growth: float = 1.5  # +50% daily rate per robot level
    upgrades: tuple = field(default_factory=lambda: DEFAULT_UPGRADES)
    # Telegram Stars top-up packs: (stars, virtual GRAM credited)
    star_packs: tuple = ((10, 0.1), (50, 0.6), (100, 1.4))


# Friendly TON address (48 chars, base64url) or raw form "<workchain>:<64 hex>".
_TON_FRIENDLY = re.compile(r"^(EQ|UQ|kQ|0Q)[A-Za-z0-9_-]{46}$")
_TON_RAW = re.compile(r"^-?\d+:[0-9a-fA-F]{64}$")


def parse_star_packs(spec: str | None) -> tuple:
    """Parse STAR_PACKS env like "10:0.1,50:0.6,100:1.4" (stars:GRAM)."""
    if not spec:
        return Config().star_packs
    packs = []
    for part in spec.split(","):
        stars, _, gram = part.strip().partition(":")
        try:
            packs.append((int(stars), float(gram)))
        except ValueError:
            continue
    return tuple(packs) or Config().star_packs


def is_valid_ton_address(address: str) -> bool:
    address = (address or "").strip()
    return bool(_TON_FRIENDLY.match(address) or _TON_RAW.match(address))


_SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    telegram_id      INTEGER PRIMARY KEY,
    username         TEXT,
    first_name       TEXT,
    language         TEXT NOT NULL DEFAULT 'ar',
    notifications    INTEGER NOT NULL DEFAULT 1,
    balance          REAL NOT NULL DEFAULT 0,
    pending          REAL NOT NULL DEFAULT 0,
    last_accrual_at  REAL NOT NULL,
    last_collect_at  REAL,
    collect_count    INTEGER NOT NULL DEFAULT 0,
    robots           INTEGER NOT NULL DEFAULT 1,
    referred_by      INTEGER,
    referral_active  INTEGER NOT NULL DEFAULT 0,
    ton_wallet       TEXT,
    wallet_changed_at REAL,
    boost_multiplier REAL NOT NULL DEFAULT 1,
    boost_start_at   REAL,
    boost_until_at   REAL,
    last_reminder_at REAL,
    created_at       REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS robots (
    user_id         INTEGER NOT NULL REFERENCES users(telegram_id),
    idx             INTEGER NOT NULL,
    level           INTEGER NOT NULL DEFAULT 1,
    pending         REAL NOT NULL DEFAULT 0,
    last_accrual_at REAL NOT NULL,
    unlocked_at     REAL NOT NULL,
    PRIMARY KEY (user_id, idx)
);
CREATE TABLE IF NOT EXISTS withdrawals (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id     INTEGER NOT NULL REFERENCES users(telegram_id),
    amount      REAL NOT NULL,
    fee         REAL NOT NULL DEFAULT 0,
    payout      REAL,
    wallet      TEXT NOT NULL,
    status      TEXT NOT NULL DEFAULT 'pending',
    created_at  REAL NOT NULL,
    decided_at  REAL,
    decided_by  INTEGER,
    tx_hash     TEXT
);
CREATE TABLE IF NOT EXISTS star_payments (
    charge_id   TEXT PRIMARY KEY,
    user_id     INTEGER NOT NULL REFERENCES users(telegram_id),
    stars       INTEGER NOT NULL,
    gram        REAL NOT NULL,
    payload     TEXT,
    created_at  REAL NOT NULL
);
"""


class Game:
    def __init__(self, db_path: str = "nexora.db", config: Config | None = None):
        self.config = config or Config()
        self.lock = threading.RLock()
        self.db = sqlite3.connect(db_path, check_same_thread=False)
        self.db.row_factory = sqlite3.Row
        self.db.executescript(_SCHEMA)
        self._migrate()
        self.db.commit()

    def _migrate(self) -> None:
        """Bring pre-Mini-App databases forward: withdrawal fee columns and
        per-robot rows for users created before the robots table existed."""
        cols = {r["name"] for r in self.db.execute("PRAGMA table_info(withdrawals)")}
        if "fee" not in cols:
            self.db.execute(
                "ALTER TABLE withdrawals ADD COLUMN fee REAL NOT NULL DEFAULT 0")
        if "payout" not in cols:
            self.db.execute("ALTER TABLE withdrawals ADD COLUMN payout REAL")
        if "tx_hash" not in cols:
            self.db.execute("ALTER TABLE withdrawals ADD COLUMN tx_hash TEXT")
        users = self.db.execute(
            """SELECT u.* FROM users u
               WHERE NOT EXISTS (SELECT 1 FROM robots r WHERE r.user_id = u.telegram_id)"""
        ).fetchall()
        for user in users:
            count = max(1, min(self.config.max_robots, user["robots"]))
            share = user["pending"] / count
            for idx in range(1, count + 1):
                self.db.execute(
                    """INSERT OR IGNORE INTO robots
                       (user_id, idx, level, pending, last_accrual_at, unlocked_at)
                       VALUES (?, ?, 1, ?, ?, ?)""",
                    (user["telegram_id"], idx, share,
                     user["last_accrual_at"], user["created_at"]),
                )

    # ------------------------------------------------------------------ util
    def _user(self, telegram_id: int) -> sqlite3.Row:
        row = self.db.execute(
            "SELECT * FROM users WHERE telegram_id = ?", (telegram_id,)
        ).fetchone()
        if row is None:
            raise GameError("user_not_found")
        return row

    def _robots(self, telegram_id: int) -> list[sqlite3.Row]:
        return self.db.execute(
            "SELECT * FROM robots WHERE user_id = ? ORDER BY idx", (telegram_id,)
        ).fetchall()

    def robot_rate(self, level: int) -> float:
        """Daily GRAM rate of one robot at ``level`` (level 1 = base rate)."""
        return self.config.base_rate_per_robot_day * (
            self.config.upgrade_rate_growth ** (level - 1)
        )

    def upgrade_cost(self, level: int) -> float:
        """Cost to raise a robot from ``level`` to ``level + 1``."""
        return self.config.upgrade_base_cost * (
            self.config.upgrade_cost_growth ** (level - 1)
        )

    def capacity(self, robots: int) -> float:
        """Legacy helper: 24h storage of ``robots`` level-1 robots."""
        return robots * self.config.base_rate_per_robot_day

    def _boost_at(self, user: sqlite3.Row, moment: float) -> float:
        if (
            user["boost_start_at"] is not None
            and user["boost_until_at"] is not None
            and user["boost_start_at"] <= moment < user["boost_until_at"]
        ):
            return user["boost_multiplier"]
        return 1.0

    def _accrued_between(self, user: sqlite3.Row, rate_per_day: float,
                         start: float, end: float) -> float:
        """GRAM earned in [start, end] at ``rate_per_day``, integrating the
        boost window exactly so mid-interval expiry is honoured."""
        if end <= start:
            return 0.0
        rate_per_second = rate_per_day / DAY
        points = [start, end]
        for boundary in (user["boost_start_at"], user["boost_until_at"]):
            if boundary is not None and start < boundary < end:
                points.append(boundary)
        points.sort()
        total = 0.0
        for a, b in zip(points, points[1:]):
            total += rate_per_second * self._boost_at(user, (a + b) / 2) * (b - a)
        return total

    def settle(self, telegram_id: int, now: float | None = None) -> float:
        """Move each robot's earnings since its last accrual into its own
        storage (capped at 24h of its rate). Returns total pending."""
        now = time.time() if now is None else now
        with self.lock:
            user = self._user(telegram_id)
            total = 0.0
            for robot in self._robots(telegram_id):
                rate = self.robot_rate(robot["level"])
                earned = self._accrued_between(
                    user, rate, robot["last_accrual_at"], now)
                pending = min(rate, robot["pending"] + earned)
                self.db.execute(
                    """UPDATE robots SET pending = ?, last_accrual_at = ?
                       WHERE user_id = ? AND idx = ?""",
                    (pending, now, telegram_id, robot["idx"]),
                )
                total += pending
            # Keep the legacy aggregate column in sync for old readers.
            self.db.execute(
                "UPDATE users SET pending = ?, last_accrual_at = ? WHERE telegram_id = ?",
                (total, now, telegram_id),
            )
            self.db.commit()
            return total

    # -------------------------------------------------------------- accounts
    def ensure_user(
        self,
        telegram_id: int,
        first_name: str = "",
        username: str = "",
        referred_by: int | None = None,
        now: float | None = None,
    ) -> dict:
        """Create the player on first /start. Referral is recorded only for
        brand-new users, never for self-referrals or unknown referrers."""
        now = time.time() if now is None else now
        with self.lock:
            existing = self.db.execute(
                "SELECT telegram_id FROM users WHERE telegram_id = ?", (telegram_id,)
            ).fetchone()
            if existing:
                self.db.execute(
                    "UPDATE users SET first_name = ?, username = ? WHERE telegram_id = ?",
                    (first_name, username, telegram_id),
                )
                self.db.commit()
                return {"user": dict(self._user(telegram_id)), "is_new": False,
                        "referral_recorded": False}

            valid_referrer = None
            if referred_by and referred_by != telegram_id:
                ref = self.db.execute(
                    "SELECT telegram_id FROM users WHERE telegram_id = ?", (referred_by,)
                ).fetchone()
                if ref:
                    valid_referrer = referred_by

            self.db.execute(
                """INSERT INTO users (telegram_id, username, first_name, referred_by,
                                      last_accrual_at, created_at)
                   VALUES (?, ?, ?, ?, ?, ?)""",
                (telegram_id, username, first_name, valid_referrer, now, now),
            )
            self.db.execute(
                """INSERT INTO robots (user_id, idx, level, pending,
                                       last_accrual_at, unlocked_at)
                   VALUES (?, 1, 1, 0, ?, ?)""",
                (telegram_id, now, now),
            )
            self.db.commit()
            return {"user": dict(self._user(telegram_id)), "is_new": True,
                    "referral_recorded": valid_referrer is not None}

    def set_language(self, telegram_id: int, language: str) -> None:
        if language not in ("ar", "en", "fr"):
            raise GameError("bad_language")
        with self.lock:
            self._user(telegram_id)
            self.db.execute(
                "UPDATE users SET language = ? WHERE telegram_id = ?",
                (language, telegram_id),
            )
            self.db.commit()

    def set_notifications(self, telegram_id: int, enabled: bool) -> None:
        with self.lock:
            self._user(telegram_id)
            self.db.execute(
                "UPDATE users SET notifications = ? WHERE telegram_id = ?",
                (1 if enabled else 0, telegram_id),
            )
            self.db.commit()

    # ---------------------------------------------------------------- status
    def active_referrals(self, telegram_id: int) -> int:
        row = self.db.execute(
            "SELECT COUNT(*) AS c FROM users WHERE referred_by = ? AND referral_active = 1",
            (telegram_id,),
        ).fetchone()
        return row["c"]

    def status(self, telegram_id: int, now: float | None = None) -> dict:
        now = time.time() if now is None else now
        with self.lock:
            self.settle(telegram_id, now)
            user = self._user(telegram_id)
            boost = self._boost_at(user, now)
            detail = []
            total_pending = 0.0
            total_capacity = 0.0
            total_rate = 0.0
            for robot in self._robots(telegram_id):
                rate = self.robot_rate(robot["level"])
                cap = rate  # storage holds exactly 24h of this robot's rate
                pending = robot["pending"]
                total_pending += pending
                total_capacity += cap
                total_rate += rate
                remaining = max(0.0, cap - pending)
                seconds_to_full = (
                    0.0 if remaining <= 1e-12
                    else remaining / (rate * boost / DAY)
                )
                detail.append({
                    "index": robot["idx"],
                    "unlocked": True,
                    "level": robot["level"],
                    "rate_per_day": rate * boost,
                    "base_rate_per_day": rate,
                    "pending": pending,
                    "capacity": cap,
                    "storage_full": pending >= cap - 1e-12,
                    "seconds_to_full": seconds_to_full,
                    "upgrade_cost": self.upgrade_cost(robot["level"]),
                })
            for idx in range(len(detail) + 1, self.config.max_robots + 1):
                detail.append({
                    "index": idx,
                    "unlocked": False,
                    "level": 1,
                    "rate_per_day": self.robot_rate(1),
                    "base_rate_per_day": self.robot_rate(1),
                    "pending": 0.0,
                    "capacity": self.robot_rate(1),
                    "storage_full": False,
                    "seconds_to_full": float(DAY),
                    "upgrade_cost": self.upgrade_cost(1),
                })
            lock_until = None
            if user["wallet_changed_at"] is not None:
                candidate = user["wallet_changed_at"] + self.config.wallet_lock_seconds
                if now < candidate:
                    lock_until = candidate
            return {
                "telegram_id": telegram_id,
                "first_name": user["first_name"],
                "username": user["username"],
                "language": user["language"],
                "notifications": bool(user["notifications"]),
                "balance": user["balance"],
                "pending": total_pending,
                "capacity": total_capacity,
                "storage_full": total_pending >= total_capacity - 1e-12,
                "robots": user["robots"],
                "max_robots": self.config.max_robots,
                "robots_detail": detail,
                "active_referrals": self.active_referrals(telegram_id),
                "rate_per_day": total_rate * boost,
                "boost_multiplier": boost,
                "boost_until_at": user["boost_until_at"] if boost > 1 else None,
                "ton_wallet": user["ton_wallet"],
                "withdrawal_locked_until": lock_until,
                "min_withdrawal": self.config.min_withdrawal,
                "withdrawal_fee": self.config.withdrawal_fee,
                "collect_count": user["collect_count"],
                "server_time": now,
            }

    def leaderboard(self, limit: int = 20, now: float | None = None) -> list[dict]:
        """Top players by balance (real DB users only)."""
        now = time.time() if now is None else now
        with self.lock:
            ids = [r["telegram_id"] for r in self.db.execute(
                "SELECT telegram_id FROM users").fetchall()]
            for uid in ids:
                self.settle(uid, now)
            rows = self.db.execute(
                """SELECT telegram_id, first_name, username, balance, pending, robots
                   FROM users ORDER BY balance DESC, pending DESC, created_at ASC
                   LIMIT ?""",
                (max(1, min(limit, 100)),),
            ).fetchall()
            return [
                {
                    "rank": i + 1,
                    "telegram_id": r["telegram_id"],
                    "first_name": r["first_name"] or "",
                    "username": r["username"] or "",
                    "balance": r["balance"],
                    "pending": r["pending"],
                    "robots": r["robots"],
                }
                for i, r in enumerate(rows)
            ]

    # ----------------------------------------------------------------- play
    def collect(self, telegram_id: int, now: float | None = None) -> dict:
        """Collect from ALL robots into the balance."""
        now = time.time() if now is None else now
        with self.lock:
            self.settle(telegram_id, now)
            user = self._user(telegram_id)
            amount = sum(r["pending"] for r in self._robots(telegram_id))
            if amount <= 0:
                raise GameError("nothing_to_collect")
            first_collect = user["collect_count"] == 0
            self.db.execute(
                """UPDATE robots SET pending = 0, last_accrual_at = ?
                   WHERE user_id = ?""",
                (now, telegram_id),
            )
            self.db.execute(
                """UPDATE users SET balance = balance + ?, pending = 0,
                       last_collect_at = ?, last_accrual_at = ?,
                       collect_count = collect_count + 1
                   WHERE telegram_id = ?""",
                (amount, now, now, telegram_id),
            )
            self.db.commit()

            referrer_event = None
            if first_collect and user["referred_by"] and not user["referral_active"]:
                self.db.execute(
                    "UPDATE users SET referral_active = 1 WHERE telegram_id = ?",
                    (telegram_id,),
                )
                self.db.commit()
                referrer_id = user["referred_by"]
                # Settle the referrer at the old fleet size before adding a
                # robot, so the new robot does not earn retroactively.
                self.settle(referrer_id, now)
                active = self.active_referrals(referrer_id)
                new_robots = min(self.config.max_robots, 1 + active)
                old_robots = self._user(referrer_id)["robots"]
                if new_robots > old_robots:
                    for idx in range(old_robots + 1, new_robots + 1):
                        self.db.execute(
                            """INSERT OR IGNORE INTO robots
                               (user_id, idx, level, pending, last_accrual_at, unlocked_at)
                               VALUES (?, ?, 1, 0, ?, ?)""",
                            (referrer_id, idx, now, now),
                        )
                    self.db.execute(
                        "UPDATE users SET robots = ? WHERE telegram_id = ?",
                        (new_robots, referrer_id),
                    )
                    self.db.commit()
                    referrer_event = {
                        "referrer_id": referrer_id,
                        "robots_before": old_robots,
                        "robots_after": new_robots,
                    }
            return {
                "amount": amount,
                "balance": self._user(telegram_id)["balance"],
                "first_collect": first_collect,
                "referrer_event": referrer_event,
            }

    def upgrade_robot(self, telegram_id: int, index: int,
                      now: float | None = None) -> dict:
        """Permanently raise one robot's level (and daily rate) for GRAM."""
        now = time.time() if now is None else now
        with self.lock:
            self.settle(telegram_id, now)
            robot = self.db.execute(
                "SELECT * FROM robots WHERE user_id = ? AND idx = ?",
                (telegram_id, index),
            ).fetchone()
            if robot is None:
                raise GameError("robot_locked")
            cost = self.upgrade_cost(robot["level"])
            user = self._user(telegram_id)
            if user["balance"] < cost - 1e-12:
                raise GameError("insufficient_balance")
            new_level = robot["level"] + 1
            self.db.execute(
                "UPDATE users SET balance = balance - ? WHERE telegram_id = ?",
                (cost, telegram_id),
            )
            # Pending is preserved; accrual restarts at the new rate from now.
            self.db.execute(
                """UPDATE robots SET level = ?, last_accrual_at = ?
                   WHERE user_id = ? AND idx = ?""",
                (new_level, now, telegram_id, index),
            )
            self.db.commit()
            return {
                "index": index,
                "level": new_level,
                "rate_per_day": self.robot_rate(new_level),
                "cost": cost,
                "next_upgrade_cost": self.upgrade_cost(new_level),
                "balance": self._user(telegram_id)["balance"],
            }

    def buy_upgrade(self, telegram_id: int, upgrade_id: str,
                    now: float | None = None) -> dict:
        """Buy a timed income boost (legacy text-bot upgrades)."""
        now = time.time() if now is None else now
        with self.lock:
            upgrade = next(
                (u for u in self.config.upgrades if u.id == upgrade_id), None
            )
            if upgrade is None:
                raise GameError("unknown_upgrade")
            self.settle(telegram_id, now)
            user = self._user(telegram_id)
            current = self._boost_at(user, now)
            if current > upgrade.multiplier:
                raise GameError("stronger_boost_active")
            if user["balance"] < upgrade.cost:
                raise GameError("insufficient_balance")
            if current == upgrade.multiplier and user["boost_until_at"]:
                start = user["boost_start_at"]
                until = user["boost_until_at"] + upgrade.duration_seconds
            else:
                start, until = now, now + upgrade.duration_seconds
            self.db.execute(
                """UPDATE users SET balance = balance - ?, boost_multiplier = ?,
                       boost_start_at = ?, boost_until_at = ?
                   WHERE telegram_id = ?""",
                (upgrade.cost, upgrade.multiplier, start, until, telegram_id),
            )
            self.db.commit()
            return {"upgrade": upgrade,
                    "balance": self._user(telegram_id)["balance"],
                    "boost_until_at": until}

    # --------------------------------------------------------------- wallet
    def set_wallet(self, telegram_id: int, address: str,
                   now: float | None = None) -> dict:
        now = time.time() if now is None else now
        address = (address or "").strip()
        if not is_valid_ton_address(address):
            raise GameError("invalid_wallet")
        with self.lock:
            user = self._user(telegram_id)
            if user["ton_wallet"] == address:
                return {"wallet": address, "changed": False, "locked_until": None}
            is_change = user["ton_wallet"] is not None
            changed_at = now if is_change else user["wallet_changed_at"]
            self.db.execute(
                "UPDATE users SET ton_wallet = ?, wallet_changed_at = ? WHERE telegram_id = ?",
                (address, changed_at, telegram_id),
            )
            self.db.commit()
            return {
                "wallet": address,
                "changed": is_change,
                "locked_until": (now + self.config.wallet_lock_seconds) if is_change else None,
            }

    def request_withdrawal(self, telegram_id: int, amount: float,
                           now: float | None = None) -> dict:
        """Create a pending withdrawal request. The gross amount is held
        (deducted) until an admin approves (manual payout of amount - fee
        outside the bot) or rejects (automatic refund of the gross amount).
        No crypto is sent by this code."""
        now = time.time() if now is None else now
        with self.lock:
            user = self._user(telegram_id)
            if not user["ton_wallet"]:
                raise GameError("wallet_not_set")
            if user["wallet_changed_at"] is not None and (
                now < user["wallet_changed_at"] + self.config.wallet_lock_seconds
            ):
                raise GameError("wallet_locked")
            if amount < self.config.min_withdrawal - 1e-12:
                raise GameError("below_min_withdrawal")
            fee = self.config.withdrawal_fee
            if amount <= fee:
                raise GameError("below_min_withdrawal")
            if amount > user["balance"] + 1e-12:
                raise GameError("insufficient_balance")
            pending = self.db.execute(
                "SELECT id FROM withdrawals WHERE user_id = ? AND status = 'pending'",
                (telegram_id,),
            ).fetchone()
            if pending:
                raise GameError("withdrawal_already_pending")
            payout = amount - fee
            self.db.execute(
                "UPDATE users SET balance = balance - ? WHERE telegram_id = ?",
                (amount, telegram_id),
            )
            cursor = self.db.execute(
                """INSERT INTO withdrawals (user_id, amount, fee, payout, wallet, created_at)
                   VALUES (?, ?, ?, ?, ?, ?)""",
                (telegram_id, amount, fee, payout, user["ton_wallet"], now),
            )
            self.db.commit()
            return {"id": cursor.lastrowid, "amount": amount, "fee": fee,
                    "payout": payout, "wallet": user["ton_wallet"],
                    "status": "pending"}

    def pending_withdrawals(self) -> list[dict]:
        rows = self.db.execute(
            """SELECT * FROM withdrawals
               WHERE status IN ('pending', 'manual_review') ORDER BY id"""
        ).fetchall()
        return [dict(r) for r in rows]

    def decide_withdrawal(self, withdrawal_id: int, approve: bool,
                          admin_id: int, now: float | None = None) -> dict:
        now = time.time() if now is None else now
        with self.lock:
            row = self.db.execute(
                "SELECT * FROM withdrawals WHERE id = ?", (withdrawal_id,)
            ).fetchone()
            if row is None:
                raise GameError("withdrawal_not_found")
            if row["status"] not in ("pending", "manual_review"):
                raise GameError("withdrawal_already_decided")
            status = "approved" if approve else "rejected"
            self.db.execute(
                "UPDATE withdrawals SET status = ?, decided_at = ?, decided_by = ? WHERE id = ?",
                (status, now, admin_id, withdrawal_id),
            )
            if not approve:  # refund the held gross amount
                self.db.execute(
                    "UPDATE users SET balance = balance + ? WHERE telegram_id = ?",
                    (row["amount"], row["user_id"]),
                )
            self.db.commit()
            return {"id": withdrawal_id, "user_id": row["user_id"],
                    "amount": row["amount"], "fee": row["fee"],
                    "payout": row["payout"], "wallet": row["wallet"],
                    "status": status}


    # ------------------------------------------------------ Telegram Stars
    def star_pack(self, stars: int) -> float | None:
        """Virtual GRAM credited for a Stars pack, or None if unknown."""
        for pack_stars, gram in self.config.star_packs:
            if pack_stars == stars:
                return gram
        return None

    def credit_stars_payment(self, telegram_id: int, charge_id: str,
                             stars: int, gram: float, payload: str = "",
                             now: float | None = None) -> dict:
        """Credit a Telegram Stars top-up exactly once.

        Idempotent on ``telegram_payment_charge_id``: Telegram may redeliver
        the successful_payment update, and a replay must not double-credit.
        """
        now = time.time() if now is None else now
        if not charge_id or stars <= 0 or gram <= 0:
            raise GameError("bad_payment")
        with self.lock:
            self._user(telegram_id)
            existing = self.db.execute(
                "SELECT * FROM star_payments WHERE charge_id = ?", (charge_id,)
            ).fetchone()
            if existing:
                return {"credited": False, "gram": existing["gram"],
                        "balance": self._user(telegram_id)["balance"]}
            self.db.execute(
                """INSERT INTO star_payments
                   (charge_id, user_id, stars, gram, payload, created_at)
                   VALUES (?, ?, ?, ?, ?, ?)""",
                (charge_id, telegram_id, stars, gram, payload, now),
            )
            self.db.execute(
                "UPDATE users SET balance = balance + ? WHERE telegram_id = ?",
                (gram, telegram_id),
            )
            self.db.commit()
            return {"credited": True, "gram": gram,
                    "balance": self._user(telegram_id)["balance"]}

    # ------------------------------------------------- automatic payout queue
    def next_pending_withdrawal(self) -> dict | None:
        row = self.db.execute(
            "SELECT * FROM withdrawals WHERE status = 'pending' ORDER BY id LIMIT 1"
        ).fetchone()
        return dict(row) if row else None

    def claim_withdrawal(self, withdrawal_id: int) -> bool:
        """Atomically move pending -> processing. False if already claimed,
        which is what makes the payout engine safe to run/retry."""
        with self.lock:
            cur = self.db.execute(
                """UPDATE withdrawals SET status = 'processing'
                   WHERE id = ? AND status = 'pending'""",
                (withdrawal_id,),
            )
            self.db.commit()
            return cur.rowcount == 1

    def mark_withdrawal_paid(self, withdrawal_id: int, tx_hash: str,
                             now: float | None = None) -> dict:
        now = time.time() if now is None else now
        with self.lock:
            cur = self.db.execute(
                """UPDATE withdrawals SET status = 'paid', tx_hash = ?,
                       decided_at = ?
                   WHERE id = ? AND status = 'processing'""",
                (tx_hash, now, withdrawal_id),
            )
            self.db.commit()
            if cur.rowcount != 1:
                raise GameError("withdrawal_not_processing")
            row = self.db.execute(
                "SELECT * FROM withdrawals WHERE id = ?", (withdrawal_id,)
            ).fetchone()
            return dict(row)

    def mark_withdrawal_manual_review(self, withdrawal_id: int) -> None:
        """Park a withdrawal for a human (over limits, or unknown outcome).
        The held balance is NOT refunded — the operator decides."""
        with self.lock:
            self.db.execute(
                """UPDATE withdrawals SET status = 'manual_review'
                   WHERE id = ? AND status IN ('pending', 'processing')""",
                (withdrawal_id,),
            )
            self.db.commit()

    def mark_withdrawal_failed(self, withdrawal_id: int,
                               now: float | None = None) -> dict:
        """Payout definitively did not happen: refund the held gross amount."""
        now = time.time() if now is None else now
        with self.lock:
            row = self.db.execute(
                "SELECT * FROM withdrawals WHERE id = ?", (withdrawal_id,)
            ).fetchone()
            if row is None or row["status"] not in ("pending", "processing"):
                raise GameError("withdrawal_not_processing")
            self.db.execute(
                """UPDATE withdrawals SET status = 'failed', decided_at = ?
                   WHERE id = ?""",
                (now, withdrawal_id),
            )
            self.db.execute(
                "UPDATE users SET balance = balance + ? WHERE telegram_id = ?",
                (row["amount"], row["user_id"]),
            )
            self.db.commit()
            return {"id": withdrawal_id, "user_id": row["user_id"],
                    "amount": row["amount"], "status": "failed"}

    def paid_total_since(self, since: float) -> float:
        row = self.db.execute(
            """SELECT COALESCE(SUM(payout), 0) AS total FROM withdrawals
               WHERE status = 'paid' AND decided_at >= ?""",
            (since,),
        ).fetchone()
        return row["total"]

    # ------------------------------------------------------------- reminders
    def users_due_reminder(self, now: float | None = None) -> list[dict]:
        """Players with notifications on whose storage is (nearly) full and
        who have not been reminded in the last 24h."""
        now = time.time() if now is None else now
        due = []
        rows = self.db.execute(
            "SELECT telegram_id FROM users WHERE notifications = 1"
        ).fetchall()
        for row in rows:
            st = self.status(row["telegram_id"], now)
            user = self._user(row["telegram_id"])
            reminded_recently = (
                user["last_reminder_at"] is not None
                and now - user["last_reminder_at"] < DAY
            )
            if st["capacity"] > 0 and st["pending"] >= 0.99 * st["capacity"] \
                    and not reminded_recently:
                due.append(st)
        return due

    def mark_reminded(self, telegram_id: int, now: float | None = None) -> None:
        now = time.time() if now is None else now
        with self.lock:
            self.db.execute(
                "UPDATE users SET last_reminder_at = ? WHERE telegram_id = ?",
                (now, telegram_id),
            )
            self.db.commit()

# ============================ i18n texts ============================
TEXTS = {
    "ar": {
        "welcome": (
            "مرحباً {name}!\n\n"
            "أهلاً بك في {bot_name}. روبوتك الأول يعمل الآن ويجمع GRAM افتراضياً كل يوم.\n"
            "يمتلئ مخزن الروبوت خلال 24 ساعة، لذا اجمع كل يوم حتى لا يضيع الدخل.\n"
            "ادعُ أصدقاء نشطين لفتح حتى 9 روبوتات إضافية، ورقِّ روبوتاتك لرفع الدخل لمدة محدودة.\n\n"
            "ملاحظة مهمة: GRAM هنا نقاط افتراضية داخل اللعبة. أي سحب حقيقي يحتاج موافقة الإدارة ودفعاً يدوياً، وليس مضموناً تلقائياً."
        ),
        "status": (
            "🤖 الروبوتات: {robots}/{max_robots}\n"
            "⚡ الدخل: {rate:.6g} GRAM/يوم\n"
            "📦 في المخزن: {pending:.6g} / {capacity:.6g} GRAM\n"
            "💰 الرصيد: {balance:.6g} GRAM (افتراضي)\n"
            "👥 أصدقاء نشطون: {active_referrals}\n"
            "👛 محفظة TON: {wallet}"
        ),
        "storage_full": "\n\n📦 المخزن ممتلئ! اجمع الآن حتى يستمر الدخل.",
        "boost_active": "\n🚀 ترقية فعالة: ×{multiplier:g} حتى {until}",
        "wallet_none": "غير مسجلة",
        "btn_collect": "📦 اجمع GRAM",
        "btn_upgrades": "🚀 الترقيات",
        "btn_invite": "👥 ادعُ أصدقاء",
        "btn_wallet": "👛 محفظة TON",
        "btn_topup": "⭐ Recharger en Stars",
        "btn_open_app": "🤖 Ouvrir le labo robots",
        "topup_title": "⭐ Achetez des GRAM virtuels avec des Telegram Stars :",
        "topup_line": "⭐ {stars} Stars — {gram:.6g} GRAM",
        "topup_invoice_title": "Recharge GRAM",
        "topup_invoice_desc": "{gram:.6g} GRAM virtuels dans le jeu Nexora",
        "topup_credited": "⭐ Recharge terminée ! {gram:.6g} GRAM ajoutés, solde {balance:.6g} GRAM.",
        "btn_topup": "⭐ شحن بالنجوم",
        "btn_open_app": "🤖 افتح مختبر الروبوتات",
        "topup_title": "⭐ اشترِ GRAM افتراضياً بنجوم تيليغرام:",
        "topup_line": "⭐ {stars} نجمة — {gram:.6g} GRAM",
        "topup_invoice_title": "شحن GRAM",
        "topup_invoice_desc": "{gram:.6g} GRAM افتراضي داخل لعبة Nexora",
        "topup_credited": "⭐ تم الشحن! أُضيف {gram:.6g} GRAM، رصيدك الآن {balance:.6g} GRAM.",
        "btn_withdraw": "💸 طلب سحب",
        "btn_language": "🌐 اللغة",
        "btn_home": "🏠 الرئيسية",
        "collected": "✅ جمعت {amount:.6g} GRAM. رصيدك الآن {balance:.6g} GRAM.",
        "nothing_to_collect": "المخزن فارغ الآن، عد لاحقاً.",
        "invite": (
            "👥 رابط دعوتك:\n{link}\n\n"
            "يُحتسب الصديق نشطاً عندما يضغط /start ويجمع GRAM مرة واحدة على الأقل.\n"
            "كل صديق نشط يفتح روبوتاً إضافياً، حتى 9 روبوتات إضافية (10 بالمجموع).\n"
            "أصدقاؤك النشطون الآن: {active_referrals} — روبوتاتك: {robots}/{max_robots}"
        ),
        "robot_unlocked": "🎉 صديق جديد أصبح نشطاً! روبوتاتك الآن {robots}.",
        "upgrades_title": "🚀 الترقيات (تُشترى بـ GRAM الافتراضي وتضاعف الدخل لمدة محدودة):",
        "upgrade_line": "×{multiplier:g} لمدة {days:g} يوم — {cost:.0f} GRAM",
        "upgrade_bought": "✅ فعّلت ترقية ×{multiplier:g} حتى {until}. رصيدك {balance:.6g} GRAM.",
        "insufficient_balance": "رصيدك لا يكفي لهذه العملية.",
        "stronger_boost_active": "عندك ترقية أقوى فعالة حالياً، انتظر انتهاءها.",
        "ask_wallet": "أرسل عنوان محفظة TON الخاصة بك (يبدأ بـ EQ أو UQ عادةً).",
        "wallet_saved": "✅ حُفظت المحفظة: {wallet}",
        "wallet_changed": "✅ غُيّرت المحفظة. لأمان حسابك، السحوبات مقفلة 24 ساعة حتى {until}.",
        "invalid_wallet": "هذا لا يبدو عنوان TON صحيحاً. تحقق وأعد الإرسال.",
        "ask_withdraw_amount": (
            "أرسل مبلغ السحب بـ GRAM (الحد الأدنى {min:.6g}).\n"
            "سيُنشأ طلب بانتظار موافقة الإدارة، والدفع — إن تم — يكون يدوياً إلى محفظتك. لا يوجد دفع تلقائي."
        ),
        "withdraw_requested": "🕐 أُنشئ طلب سحب #{id} بمبلغ {amount:.6g} GRAM إلى {wallet}. بانتظار موافقة الإدارة.",
        "wallet_not_set": "سجّل محفظة TON أولاً من زر المحفظة.",
        "wallet_locked": "السحوبات مقفلة مؤقتاً بعد تغيير المحفظة (24 ساعة). حاول لاحقاً.",
        "below_min_withdrawal": "المبلغ أقل من الحد الأدنى للسحب.",
        "withdrawal_already_pending": "عندك طلب سحب قيد المراجعة، انتظر قرار الإدارة أولاً.",
        "withdraw_approved": "✅ وافقت الإدارة على طلب سحبك #{id} بمبلغ {amount:.6g} GRAM. سيتم الدفع يدوياً إلى محفظتك.",
        "withdraw_rejected": "❌ رُفض طلب سحبك #{id} وأُعيد {amount:.6g} GRAM إلى رصيدك.",
        "choose_language": "اختر اللغة:",
        "language_set": "✅ تم تغيير اللغة إلى العربية.",
        "notify_off": "🔕 أُوقفت الإشعارات. فعّلها بـ /notify.",
        "notify_on": "🔔 فُعّلت الإشعارات. سنذكّرك عندما يمتلئ المخزن.",
        "reminder": "📦 مخزن روبوتاتك ممتلئ تقريباً ({pending:.6g} GRAM). اجمع الآن حتى لا يضيع الدخل!",
        "help": (
            "الأوامر:\n/start — البداية والقائمة\n/invite — رابط الدعوة\n"
            "/language — تغيير اللغة\n/stop — إيقاف الإشعارات\n/notify — تشغيل الإشعارات"
        ),
        "bad_amount": "أرسل رقماً صحيحاً للمبلغ.",
        "generic_error": "حدث خطأ، حاول مرة أخرى.",
    },
    "en": {
        "welcome": (
            "Hello {name}!\n\n"
            "Welcome to {bot_name}. Your first robot is already working and collecting virtual GRAM every day.\n"
            "Robot storage fills within 24 hours, so collect daily or income is lost.\n"
            "Invite active friends to unlock up to 9 extra robots, and upgrade to boost income for a limited time.\n\n"
            "Important: GRAM here is a virtual in-game balance. Any real payout needs admin approval and manual payment; it is never automatic or guaranteed."
        ),
        "status": (
            "🤖 Robots: {robots}/{max_robots}\n"
            "⚡ Income: {rate:.6g} GRAM/day\n"
            "📦 In storage: {pending:.6g} / {capacity:.6g} GRAM\n"
            "💰 Balance: {balance:.6g} GRAM (virtual)\n"
            "👥 Active friends: {active_referrals}\n"
            "👛 TON wallet: {wallet}"
        ),
        "storage_full": "\n\n📦 Storage is full! Collect now so income keeps flowing.",
        "boost_active": "\n🚀 Active upgrade: ×{multiplier:g} until {until}",
        "wallet_none": "not set",
        "btn_collect": "📦 Collect GRAM",
        "btn_upgrades": "🚀 Upgrades",
        "btn_invite": "👥 Invite friends",
        "btn_wallet": "👛 TON wallet",
        "btn_topup": "⭐ Top up with Stars",
        "btn_open_app": "🤖 Open the Robot Lab",
        "topup_title": "⭐ Buy virtual GRAM with Telegram Stars:",
        "topup_line": "⭐ {stars} Stars — {gram:.6g} GRAM",
        "topup_invoice_title": "GRAM top-up",
        "topup_invoice_desc": "{gram:.6g} virtual GRAM in the Nexora game",
        "topup_credited": "⭐ Top-up complete! {gram:.6g} GRAM added, balance {balance:.6g} GRAM.",
        "btn_withdraw": "💸 Request withdrawal",
        "btn_language": "🌐 Language",
        "btn_home": "🏠 Home",
        "collected": "✅ Collected {amount:.6g} GRAM. Balance: {balance:.6g} GRAM.",
        "nothing_to_collect": "Storage is empty right now, come back later.",
        "invite": (
            "👥 Your invite link:\n{link}\n\n"
            "A friend counts as active after pressing /start and collecting GRAM at least once.\n"
            "Each active friend unlocks one extra robot, up to 9 extra (10 total).\n"
            "Active friends now: {active_referrals} — robots: {robots}/{max_robots}"
        ),
        "robot_unlocked": "🎉 A new friend became active! You now have {robots} robots.",
        "upgrades_title": "🚀 Upgrades (bought with virtual GRAM, multiply income for a limited time):",
        "upgrade_line": "×{multiplier:g} for {days:g} day(s) — {cost:.0f} GRAM",
        "upgrade_bought": "✅ Upgrade ×{multiplier:g} active until {until}. Balance: {balance:.6g} GRAM.",
        "insufficient_balance": "Your balance is not enough for this.",
        "stronger_boost_active": "A stronger upgrade is already active; wait for it to expire.",
        "ask_wallet": "Send your TON wallet address (usually starts with EQ or UQ).",
        "wallet_saved": "✅ Wallet saved: {wallet}",
        "wallet_changed": "✅ Wallet changed. For account security, withdrawals are locked for 24 hours until {until}.",
        "invalid_wallet": "That does not look like a valid TON address. Check and resend.",
        "ask_withdraw_amount": (
            "Send the withdrawal amount in GRAM (minimum {min:.6g}).\n"
            "This creates a request pending admin approval; payment, if approved, is manual. There is no automatic payout."
        ),
        "withdraw_requested": "🕐 Withdrawal request #{id} created: {amount:.6g} GRAM to {wallet}. Waiting for admin approval.",
        "wallet_not_set": "Set your TON wallet first from the wallet button.",
        "wallet_locked": "Withdrawals are temporarily locked after a wallet change (24 hours). Try later.",
        "below_min_withdrawal": "Amount is below the minimum withdrawal.",
        "withdrawal_already_pending": "You already have a withdrawal under review; wait for the admin decision.",
        "withdraw_approved": "✅ Admin approved withdrawal #{id} of {amount:.6g} GRAM. Payment will be sent manually to your wallet.",
        "withdraw_rejected": "❌ Withdrawal #{id} was rejected and {amount:.6g} GRAM was refunded to your balance.",
        "choose_language": "Choose your language:",
        "language_set": "✅ Language set to English.",
        "notify_off": "🔕 Notifications off. Turn them on with /notify.",
        "notify_on": "🔔 Notifications on. We will remind you when storage is full.",
        "reminder": "📦 Your robot storage is nearly full ({pending:.6g} GRAM). Collect now so income is not lost!",
        "help": (
            "Commands:\n/start — start and menu\n/invite — invite link\n"
            "/language — change language\n/stop — stop notifications\n/notify — enable notifications"
        ),
        "bad_amount": "Send a valid number for the amount.",
        "generic_error": "Something went wrong, please try again.",
    },
    "fr": {
        "welcome": (
            "Bonjour {name} !\n\n"
            "Bienvenue sur {bot_name}. Votre premier robot travaille déjà et collecte des GRAM virtuels chaque jour.\n"
            "Le stockage se remplit en 24 heures : collectez chaque jour pour ne rien perdre.\n"
            "Invitez des amis actifs pour débloquer jusqu'à 9 robots supplémentaires, et améliorez-les pour booster le revenu temporairement.\n\n"
            "Important : le GRAM est ici un solde virtuel. Tout paiement réel exige l'approbation de l'admin et un envoi manuel ; rien n'est automatique ni garanti."
        ),
        "status": (
            "🤖 Robots : {robots}/{max_robots}\n"
            "⚡ Revenu : {rate:.6g} GRAM/jour\n"
            "📦 Stockage : {pending:.6g} / {capacity:.6g} GRAM\n"
            "💰 Solde : {balance:.6g} GRAM (virtuel)\n"
            "👥 Amis actifs : {active_referrals}\n"
            "👛 Portefeuille TON : {wallet}"
        ),
        "storage_full": "\n\n📦 Stockage plein ! Collectez maintenant.",
        "boost_active": "\n🚀 Amélioration active : ×{multiplier:g} jusqu'au {until}",
        "wallet_none": "non défini",
        "btn_collect": "📦 Collecter GRAM",
        "btn_upgrades": "🚀 Améliorations",
        "btn_invite": "👥 Inviter des amis",
        "btn_wallet": "👛 Portefeuille TON",
        "btn_withdraw": "💸 Demander un retrait",
        "btn_language": "🌐 Langue",
        "btn_home": "🏠 Accueil",
        "collected": "✅ {amount:.6g} GRAM collectés. Solde : {balance:.6g} GRAM.",
        "nothing_to_collect": "Le stockage est vide pour le moment, revenez plus tard.",
        "invite": (
            "👥 Votre lien d'invitation :\n{link}\n\n"
            "Un ami est actif après /start et une première collecte.\n"
            "Chaque ami actif débloque un robot supplémentaire, jusqu'à 9 (10 au total).\n"
            "Amis actifs : {active_referrals} — robots : {robots}/{max_robots}"
        ),
        "robot_unlocked": "🎉 Un nouvel ami est actif ! Vous avez maintenant {robots} robots.",
        "upgrades_title": "🚀 Améliorations (achetées en GRAM virtuels, revenu multiplié temporairement) :",
        "upgrade_line": "×{multiplier:g} pendant {days:g} jour(s) — {cost:.0f} GRAM",
        "upgrade_bought": "✅ Amélioration ×{multiplier:g} active jusqu'au {until}. Solde : {balance:.6g} GRAM.",
        "insufficient_balance": "Solde insuffisant pour cette opération.",
        "stronger_boost_active": "Une amélioration plus forte est déjà active.",
        "ask_wallet": "Envoyez l'adresse de votre portefeuille TON (commence souvent par EQ ou UQ).",
        "wallet_saved": "✅ Portefeuille enregistré : {wallet}",
        "wallet_changed": "✅ Portefeuille modifié. Retraits bloqués 24 heures jusqu'au {until} pour la sécurité.",
        "invalid_wallet": "Adresse TON invalide. Vérifiez et renvoyez.",
        "ask_withdraw_amount": (
            "Envoyez le montant du retrait en GRAM (minimum {min:.6g}).\n"
            "Cela crée une demande en attente d'approbation admin ; le paiement éventuel est manuel, jamais automatique."
        ),
        "withdraw_requested": "🕐 Demande de retrait #{id} créée : {amount:.6g} GRAM vers {wallet}. En attente d'approbation.",
        "wallet_not_set": "Définissez d'abord votre portefeuille TON.",
        "wallet_locked": "Retraits temporairement bloqués après changement de portefeuille (24 h).",
        "below_min_withdrawal": "Montant inférieur au minimum de retrait.",
        "withdrawal_already_pending": "Un retrait est déjà en cours de révision.",
        "withdraw_approved": "✅ Retrait #{id} de {amount:.6g} GRAM approuvé. Paiement manuel vers votre portefeuille.",
        "withdraw_rejected": "❌ Retrait #{id} refusé ; {amount:.6g} GRAM remboursés sur votre solde.",
        "choose_language": "Choisissez votre langue :",
        "language_set": "✅ Langue définie : français.",
        "notify_off": "🔕 Notifications désactivées. Réactivez avec /notify.",
        "notify_on": "🔔 Notifications activées. Rappel quand le stockage est plein.",
        "reminder": "📦 Stockage presque plein ({pending:.6g} GRAM). Collectez maintenant !",
        "help": (
            "Commandes :\n/start — démarrer\n/invite — lien d'invitation\n"
            "/language — changer la langue\n/stop — couper les notifications\n/notify — activer les notifications"
        ),
        "bad_amount": "Envoyez un montant valide.",
        "generic_error": "Une erreur est survenue, réessayez.",
    },
}


def t(language: str, key: str, **kwargs) -> str:
    lang = language if language in TEXTS else "ar"
    template = TEXTS[lang].get(key) or TEXTS["ar"].get(key) or key
    return template.format(**kwargs) if kwargs else template

# ============================ payout queue ==========================
class PayoutNotConfigured(Exception):
    """Operator wallet / TON library not set up. Engine must not run."""


class PayoutRejected(Exception):
    """The transfer definitively did NOT happen (safe to refund)."""


class PayoutUnknown(Exception):
    """Outcome unknown — money may have left. Never auto-refund/retry."""


class Signer:
    """Interface a real TON adapter must implement.

    Amounts are in GRAM units of the game economy; the adapter is
    responsible for mapping them to the actual on-chain asset/amount the
    operator funds (e.g. a jetton or TON equivalent) and for converting
    units correctly. ``send`` must return the transaction hash.
    """

    def balance(self) -> float:
        """Available payout balance, in GRAM-equivalent units."""
        raise NotImplementedError

    def send(self, wallet: str, amount: float, comment: str) -> str:
        """Broadcast a transfer; return tx hash.

        Raise PayoutRejected only when certain nothing was sent, and
        PayoutUnknown when the outcome cannot be determined.
        """
        raise NotImplementedError


class EnvWalletSigner(Signer):
    """TODO adapter: wire a real TON library here.

    The mnemonic/private key is read from the environment at construction
    and held in memory only. Example with pytoniq (install it yourself;
    it is NOT a stdlib dependency of this project):

        from pytoniq import WalletV4R2, LiteBalancer
        wallet = WalletV4R2.from_mnemonic(provider, mnemonic.split())
        tx = await wallet.transfer(destination=wallet_addr, amount=...)

    Until that is implemented and tested on testnet with the operator's
    own funded wallet, every call raises PayoutNotConfigured so no fake
    payout can ever be recorded.
    """

    def __init__(self):
        self._mnemonic = os.environ.get("TON_WALLET_MNEMONIC", "").strip()
        self._private_key = os.environ.get("TON_WALLET_PRIVATE_KEY", "").strip()
        if not (self._mnemonic or self._private_key):
            raise PayoutNotConfigured(
                "TON_WALLET_MNEMONIC or TON_WALLET_PRIVATE_KEY env var required")
        # Deliberately do not keep/print the secret anywhere else.

    def balance(self) -> float:
        raise PayoutNotConfigured(
            "No TON library adapter implemented yet — see EnvWalletSigner TODO")

    def send(self, wallet: str, amount: float, comment: str) -> str:
        raise PayoutNotConfigured(
            "No TON library adapter implemented yet — see EnvWalletSigner TODO")


def _utc_day_start(now: float) -> float:
    dt = datetime.fromtimestamp(now, tz=timezone.utc)
    return dt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp()


def process_queue(game: Game, signer: Signer, max_per_payout: float,
                  max_daily: float, now: float | None = None) -> dict:
    """Process pending withdrawals until the queue is empty or a limit hits.

    Returns a summary dict; each withdrawal ends in exactly one of:
    paid (tx hash recorded), manual_review (over limit / unknown outcome),
    failed (definitively rejected, player refunded), or left pending
    (insufficient operator balance — retry after funding).
    """
    now = time.time() if now is None else now
    summary = {"paid": [], "manual_review": [], "failed": [],
               "left_pending": [], "stopped": None}
    while True:
        withdrawal = game.next_pending_withdrawal()
        if withdrawal is None:
            break
        payout = withdrawal["payout"]
        if payout is None:  # legacy rows before the fee column
            payout = withdrawal["amount"]
        if payout > max_per_payout:
            game.mark_withdrawal_manual_review(withdrawal["id"])
            summary["manual_review"].append(withdrawal["id"])
            continue
        if game.paid_total_since(_utc_day_start(now)) + payout > max_daily:
            game.mark_withdrawal_manual_review(withdrawal["id"])
            summary["manual_review"].append(withdrawal["id"])
            continue
        try:
            available = signer.balance()
        except PayoutNotConfigured:
            raise
        except Exception as exc:  # balance hook failed: stop, touch nothing
            summary["stopped"] = f"balance_check_failed: {exc}"
            break
        if available < payout:
            summary["left_pending"].append(withdrawal["id"])
            summary["stopped"] = "insufficient_operator_balance"
            break
        if not game.claim_withdrawal(withdrawal["id"]):
            continue  # someone else claimed it; move on
        try:
            tx_hash = signer.send(
                withdrawal["wallet"], payout,
                comment=f"Nexora withdrawal #{withdrawal['id']}",
            )
        except PayoutRejected:
            game.mark_withdrawal_failed(withdrawal["id"], now=now)
            summary["failed"].append(withdrawal["id"])
            continue
        except PayoutUnknown:
            game.mark_withdrawal_manual_review(withdrawal["id"])
            summary["manual_review"].append(withdrawal["id"])
            continue
        except PayoutNotConfigured:
            # Config vanished mid-run: park it, never refund blindly.
            game.mark_withdrawal_manual_review(withdrawal["id"])
            raise
        game.mark_withdrawal_paid(withdrawal["id"], tx_hash, now=now)
        summary["paid"].append({"id": withdrawal["id"], "tx_hash": tx_hash})
    return summary


def payout_main(argv: list[str]) -> int:
    if os.environ.get("AUTO_PAYOUT", "").strip() != "1":
        print("AUTO_PAYOUT is not 1 — automatic payout disabled. "
              "Withdrawals stay pending for manual /admin review.")
        return 0
    try:
        signer = EnvWalletSigner()
        signer.balance()  # fail fast if the adapter is not implemented
    except PayoutNotConfigured as exc:
        print(f"Automatic payout not configured: {exc}")
        return 2
    config = Config(
        base_rate_per_robot_day=float(os.environ.get("BASE_RATE", "0.001")),
        min_withdrawal=float(os.environ.get("MIN_WITHDRAWAL", "0.01")),
    )
    game = Game(os.environ.get("DB_PATH", "nexora.db"), config)
    max_per = float(os.environ.get("MAX_AUTO_PAYOUT", "0.1"))
    max_daily = float(os.environ.get("MAX_DAILY_PAYOUT", "1.0"))
    loop_seconds = 0
    if "--loop" in argv:
        idx = argv.index("--loop")
        loop_seconds = int(argv[idx + 1]) if idx + 1 < len(argv) else 60
    while True:
        summary = process_queue(game, signer, max_per, max_daily)
        print(f"payout run: {summary}")
        if not loop_seconds:
            return 0
        time.sleep(loop_seconds)

# ============================ telegram bot ==========================
def fmt_ts(ts: float) -> str:
    return datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


class Telegram:
    def __init__(self, token: str):
        self.base = f"https://api.telegram.org/bot{token}"

    def call(self, method: str, **params):
        data = json.dumps(params).encode()
        request = urllib.request.Request(
            f"{self.base}/{method}",
            data=data,
            headers={"Content-Type": "application/json"},
        )
        try:
            with urllib.request.urlopen(request, timeout=40) as response:
                payload = json.loads(response.read().decode())
        except (urllib.error.URLError, TimeoutError, OSError,
                json.JSONDecodeError) as exc:
            print(f"[telegram] {method} failed: {exc}", file=sys.stderr)
            return None
        if not payload.get("ok"):
            print(f"[telegram] {method} error: {payload}", file=sys.stderr)
            return None
        return payload["result"]

    def send(self, chat_id: int, text: str, keyboard=None):
        params = {"chat_id": chat_id, "text": text}
        if keyboard:
            params["reply_markup"] = {"inline_keyboard": keyboard}
        return self.call("sendMessage", **params)

    def edit(self, chat_id: int, message_id: int, text: str, keyboard=None):
        params = {"chat_id": chat_id, "message_id": message_id, "text": text}
        if keyboard:
            params["reply_markup"] = {"inline_keyboard": keyboard}
        return self.call("editMessageText", **params)


class Bot:
    def __init__(self):
        token = os.environ.get("BOT_TOKEN", "").strip()
        if not token:
            sys.exit("BOT_TOKEN environment variable is required (get one from @BotFather).")
        self.tg = Telegram(token)
        self.username = os.environ.get("BOT_USERNAME", "").strip().lstrip("@")
        self.admin_id = int(os.environ.get("ADMIN_ID", "0") or 0) or None
        config = Config(
            bot_name=os.environ.get("BOT_NAME", "Nexora"),
            base_rate_per_robot_day=float(os.environ.get("BASE_RATE", "0.001")),
            min_withdrawal=float(os.environ.get("MIN_WITHDRAWAL", "0.01")),
            star_packs=parse_star_packs(os.environ.get("STAR_PACKS")),
        )
        self.config = config
        self.game = Game(os.environ.get("DB_PATH", "nexora.db"), config)
        self.miniapp_url = (os.environ.get("MINIAPP_URL", "").strip()
                            or os.environ.get("RENDER_EXTERNAL_URL", "").strip()).rstrip("/")
        self.awaiting: dict[int, str] = {}  # user_id -> "wallet" | "withdraw"
        self.offset = 0
        self.last_reminder_check = 0.0

    # ------------------------------------------------------------- rendering
    def home_keyboard(self, lang: str):
        return [
            [{"text": t(lang, "btn_collect"), "callback_data": "collect"}],
            [
                {"text": t(lang, "btn_upgrades"), "callback_data": "upgrades"},
                {"text": t(lang, "btn_invite"), "callback_data": "invite"},
            ],
            [
                {"text": t(lang, "btn_wallet"), "callback_data": "wallet"},
                {"text": t(lang, "btn_withdraw"), "callback_data": "withdraw"},
            ],
            [
                {"text": t(lang, "btn_topup"), "callback_data": "topup"},
                {"text": t(lang, "btn_language"), "callback_data": "language"},
            ],
        ]

    def status_text(self, user_id: int) -> tuple[str, str]:
        st = self.game.status(user_id)
        lang = st["language"]
        text = t(
            lang, "status",
            robots=st["robots"], max_robots=st["max_robots"],
            rate=st["rate_per_day"], pending=st["pending"],
            capacity=st["capacity"], balance=st["balance"],
            active_referrals=st["active_referrals"],
            wallet=st["ton_wallet"] or t(lang, "wallet_none"),
        )
        if st["boost_multiplier"] > 1 and st["boost_until_at"]:
            text += t(lang, "boost_active",
                      multiplier=st["boost_multiplier"],
                      until=fmt_ts(st["boost_until_at"]))
        if st["storage_full"]:
            text += t(lang, "storage_full")
        return text, lang

    def show_home(self, chat_id: int, user_id: int, message_id: int | None = None,
                  prefix: str = ""):
        text, lang = self.status_text(user_id)
        if prefix:
            text = prefix + "\n\n" + text
        keyboard = self.home_keyboard(lang)
        if message_id:
            self.tg.edit(chat_id, message_id, text, keyboard)
        else:
            self.tg.send(chat_id, text, keyboard)

    def error_text(self, lang: str, err: GameError) -> str:
        known = {
            "nothing_to_collect", "insufficient_balance", "stronger_boost_active",
            "invalid_wallet", "wallet_not_set", "wallet_locked",
            "below_min_withdrawal", "withdrawal_already_pending",
        }
        return t(lang, err.code) if err.code in known else t(lang, "generic_error")

    # -------------------------------------------------------------- handlers
    def handle_start(self, chat_id: int, user: dict, payload: str):
        referred_by = None
        if payload.startswith("ref_"):
            try:
                referred_by = int(payload[4:])
            except ValueError:
                referred_by = None
        result = self.game.ensure_user(
            user["id"], user.get("first_name", ""), user.get("username", ""),
            referred_by=referred_by,
        )
        lang = result["user"]["language"]
        if result["is_new"]:
            self.tg.send(chat_id, t(
                lang, "welcome",
                name=user.get("first_name", ""), bot_name=self.config.bot_name,
            ))
        if self.miniapp_url:
            url = self.miniapp_url
            if payload.startswith("ref_"):
                sep = "&" if "?" in url else "?"
                url = f"{url}{sep}startapp={payload}"
            text, _ = self.status_text(user["id"])
            self.tg.send(chat_id, text, [[{
                "text": t(lang, "btn_open_app"),
                "web_app": {"url": url},
            }]])
        else:
            self.show_home(chat_id, user["id"])

    def handle_invite(self, chat_id: int, user_id: int, message_id=None):
        st = self.game.status(user_id)
        lang = st["language"]
        if self.username:
            link = f"https://t.me/{self.username}?start=ref_{user_id}"
        else:
            link = f"(set BOT_USERNAME) ?start=ref_{user_id}"
        text = t(lang, "invite", link=link,
                 active_referrals=st["active_referrals"],
                 robots=st["robots"], max_robots=st["max_robots"])
        keyboard = [[{"text": t(lang, "btn_home"), "callback_data": "home"}]]
        if message_id:
            self.tg.edit(chat_id, message_id, text, keyboard)
        else:
            self.tg.send(chat_id, text, keyboard)

    def handle_language_menu(self, chat_id: int, user_id: int, message_id=None):
        lang = self.game.status(user_id)["language"]
        keyboard = [
            [{"text": "العربية 🇸🇦", "callback_data": "lang:ar"}],
            [{"text": "English 🇬🇧", "callback_data": "lang:en"}],
            [{"text": "Français 🇫🇷", "callback_data": "lang:fr"}],
        ]
        text = t(lang, "choose_language")
        if message_id:
            self.tg.edit(chat_id, message_id, text, keyboard)
        else:
            self.tg.send(chat_id, text, keyboard)


    # ---------------------------------------------------------- Stars top-up
    def invoice_payload(self, stars: int, gram: float) -> str:
        return f"topup:{stars}:{gram}"

    def parse_invoice_payload(self, payload: str):
        parts = (payload or "").split(":")
        if len(parts) != 3 or parts[0] != "topup":
            return None
        try:
            stars, gram = int(parts[1]), float(parts[2])
        except ValueError:
            return None
        # Only honour packs the operator currently offers.
        if self.game.star_pack(stars) != gram:
            return None
        return stars, gram

    def handle_topup_menu(self, chat_id: int, user_id: int, message_id=None):
        lang = self.game.status(user_id)["language"]
        keyboard = [
            [{
                "text": t(lang, "topup_line", stars=stars, gram=gram),
                "callback_data": f"topup:{stars}",
            }]
            for stars, gram in self.config.star_packs
        ]
        keyboard.append([{"text": t(lang, "btn_home"), "callback_data": "home"}])
        if message_id:
            self.tg.edit(chat_id, message_id, t(lang, "topup_title"), keyboard)
        else:
            self.tg.send(chat_id, t(lang, "topup_title"), keyboard)

    def send_topup_invoice(self, chat_id: int, user_id: int, stars: int):
        lang = self.game.status(user_id)["language"]
        gram = self.game.star_pack(stars)
        if gram is None:
            self.tg.send(chat_id, t(lang, "generic_error"))
            return
        # Telegram Stars: currency XTR, no provider_token needed.
        self.tg.call(
            "sendInvoice",
            chat_id=chat_id,
            title=t(lang, "topup_invoice_title"),
            description=t(lang, "topup_invoice_desc", gram=gram),
            payload=self.invoice_payload(stars, gram),
            currency="XTR",
            prices=[{"label": f"{gram:.6g} GRAM", "amount": stars}],
        )

    def handle_pre_checkout(self, query: dict):
        parsed = self.parse_invoice_payload(query.get("invoice_payload", ""))
        ok = parsed is not None and query.get("currency") == "XTR" \
            and query.get("total_amount") == parsed[0]
        params = {"pre_checkout_query_id": query["id"], "ok": ok}
        if not ok:
            params["error_message"] = "Unknown top-up pack."
        self.tg.call("answerPreCheckoutQuery", **params)

    def handle_successful_payment(self, chat_id: int, user: dict, payment: dict):
        user_id = user["id"]
        self.game.ensure_user(user_id, user.get("first_name", ""),
                              user.get("username", ""))
        lang = self.game.status(user_id)["language"]
        parsed = self.parse_invoice_payload(payment.get("invoice_payload", ""))
        if parsed is None or payment.get("currency") != "XTR":
            return
        stars, gram = parsed
        if payment.get("total_amount") != stars:
            return
        result = self.game.credit_stars_payment(
            user_id,
            charge_id=payment.get("telegram_payment_charge_id", ""),
            stars=stars, gram=gram,
            payload=payment.get("invoice_payload", ""),
        )
        if result["credited"]:
            self.tg.send(chat_id, t(lang, "topup_credited",
                                    gram=result["gram"],
                                    balance=result["balance"]))

    def handle_admin(self, chat_id: int, user_id: int):
        if not self.admin_id or user_id != self.admin_id:
            return
        pending = self.game.pending_withdrawals()
        if not pending:
            self.tg.send(chat_id, "No pending withdrawal requests.")
            return
        for w in pending:
            self.tg.send(
                chat_id,
                f"Withdrawal #{w['id']}\nUser: {w['user_id']}\n"
                f"Amount: {w['amount']:.6g} GRAM (fee {w.get('fee') or 0:.6g}, "
                f"pay out {w.get('payout') if w.get('payout') is not None else w['amount']:.6g})\n"
                f"Status: {w['status']}\nWallet: {w['wallet']}\n"
                f"Requested: {fmt_ts(w['created_at'])}\n"
                "Approve = you pay manually from your own wallet. Reject = refund.",
                [[
                    {"text": "✅ Approve", "callback_data": f"wd:{w['id']}:approve"},
                    {"text": "❌ Reject", "callback_data": f"wd:{w['id']}:reject"},
                ]],
            )

    def handle_message(self, message: dict):
        chat_id = message["chat"]["id"]
        user = message.get("from", {})
        user_id = user.get("id")
        text = (message.get("text") or "").strip()
        if not user_id:
            return
        self.game.ensure_user(user_id, user.get("first_name", ""),
                              user.get("username", ""))
        lang = self.game.status(user_id)["language"]

        if message.get("successful_payment"):
            self.handle_successful_payment(
                chat_id, user, message["successful_payment"])
            return
        if text.startswith("/"):
            command, _, payload = text[1:].partition(" ")
            command = command.split("@")[0].lower()
            self.awaiting.pop(user_id, None)
            if command == "start":
                self.handle_start(chat_id, user, payload.strip())
            elif command == "invite":
                self.handle_invite(chat_id, user_id)
            elif command == "language":
                self.handle_language_menu(chat_id, user_id)
            elif command == "stop":
                self.game.set_notifications(user_id, False)
                self.tg.send(chat_id, t(lang, "notify_off"))
            elif command == "notify":
                self.game.set_notifications(user_id, True)
                self.tg.send(chat_id, t(lang, "notify_on"))
            elif command == "topup":
                self.handle_topup_menu(chat_id, user_id)
            elif command == "admin":
                self.handle_admin(chat_id, user_id)
            else:
                self.tg.send(chat_id, t(lang, "help"))
            return

        awaiting = self.awaiting.pop(user_id, None)
        if awaiting == "wallet":
            try:
                result = self.game.set_wallet(user_id, text)
            except GameError as err:
                self.tg.send(chat_id, self.error_text(lang, err))
                return
            if result["changed"]:
                self.tg.send(chat_id, t(lang, "wallet_changed",
                                        until=fmt_ts(result["locked_until"])))
            else:
                self.tg.send(chat_id, t(lang, "wallet_saved", wallet=result["wallet"]))
            self.show_home(chat_id, user_id)
        elif awaiting == "withdraw":
            try:
                amount = float(text.replace(",", "."))
            except ValueError:
                self.tg.send(chat_id, t(lang, "bad_amount"))
                return
            try:
                result = self.game.request_withdrawal(user_id, amount)
            except GameError as err:
                self.tg.send(chat_id, self.error_text(lang, err))
                return
            self.tg.send(chat_id, t(lang, "withdraw_requested", id=result["id"],
                                    amount=result["amount"], wallet=result["wallet"]))
            if self.admin_id:
                self.tg.send(
                    self.admin_id,
                    f"New withdrawal request #{result['id']}: {result['amount']:.6g} GRAM\n"
                    f"User {user_id} → {result['wallet']}\nUse /admin to decide.",
                )
            self.show_home(chat_id, user_id)
        else:
            self.show_home(chat_id, user_id)

    def handle_callback(self, callback: dict):
        self.tg.call("answerCallbackQuery", callback_query_id=callback["id"])
        user = callback.get("from", {})
        user_id = user.get("id")
        message = callback.get("message", {})
        chat_id = message.get("chat", {}).get("id")
        message_id = message.get("message_id")
        data = callback.get("data", "")
        if not user_id or not chat_id:
            return
        self.game.ensure_user(user_id, user.get("first_name", ""),
                              user.get("username", ""))
        lang = self.game.status(user_id)["language"]

        try:
            if data == "home":
                self.show_home(chat_id, user_id, message_id)
            elif data == "collect":
                result = self.game.collect(user_id)
                prefix = t(lang, "collected", amount=result["amount"],
                           balance=result["balance"])
                event = result.get("referrer_event")
                if event:
                    ref_lang = self.game.status(event["referrer_id"])["language"]
                    self.tg.send(event["referrer_id"], t(
                        ref_lang, "robot_unlocked", robots=event["robots_after"]))
                self.show_home(chat_id, user_id, message_id, prefix=prefix)
            elif data == "upgrades":
                keyboard = [
                    [{
                        "text": t(lang, "upgrade_line", multiplier=u.multiplier,
                                  days=u.duration_seconds / 86400, cost=u.cost),
                        "callback_data": f"buy:{u.id}",
                    }]
                    for u in self.config.upgrades
                ]
                keyboard.append([{"text": t(lang, "btn_home"), "callback_data": "home"}])
                self.tg.edit(chat_id, message_id, t(lang, "upgrades_title"), keyboard)
            elif data.startswith("buy:"):
                result = self.game.buy_upgrade(user_id, data[4:])
                prefix = t(lang, "upgrade_bought",
                           multiplier=result["upgrade"].multiplier,
                           until=fmt_ts(result["boost_until_at"]),
                           balance=result["balance"])
                self.show_home(chat_id, user_id, message_id, prefix=prefix)
            elif data == "topup":
                self.handle_topup_menu(chat_id, user_id, message_id)
            elif data.startswith("topup:"):
                self.send_topup_invoice(chat_id, user_id, int(data[6:]))
            elif data == "invite":
                self.handle_invite(chat_id, user_id, message_id)
            elif data == "wallet":
                self.awaiting[user_id] = "wallet"
                self.tg.send(chat_id, t(lang, "ask_wallet"))
            elif data == "withdraw":
                self.awaiting[user_id] = "withdraw"
                self.tg.send(chat_id, t(lang, "ask_withdraw_amount",
                                        min=self.config.min_withdrawal))
            elif data == "language":
                self.handle_language_menu(chat_id, user_id, message_id)
            elif data.startswith("lang:"):
                self.game.set_language(user_id, data[5:])
                new_lang = data[5:]
                self.show_home(chat_id, user_id, message_id,
                               prefix=t(new_lang, "language_set"))
            elif data.startswith("wd:"):
                if not self.admin_id or user_id != self.admin_id:
                    return
                _, wid, decision = data.split(":")
                result = self.game.decide_withdrawal(
                    int(wid), approve=(decision == "approve"), admin_id=user_id)
                user_lang = self.game.status(result["user_id"])["language"]
                key = "withdraw_approved" if result["status"] == "approved" else "withdraw_rejected"
                self.tg.send(result["user_id"], t(user_lang, key, id=result["id"],
                                                  amount=result["amount"]))
                self.tg.edit(chat_id, message_id,
                             f"Withdrawal #{result['id']}: {result['status']}")
        except GameError as err:
            self.show_home(chat_id, user_id, message_id,
                           prefix=self.error_text(lang, err))

    # ------------------------------------------------------------------ loop
    def check_reminders(self):
        now = time.time()
        if now - self.last_reminder_check < 3600:
            return
        self.last_reminder_check = now
        for st in self.game.users_due_reminder(now):
            self.tg.send(st["telegram_id"], t(st["language"], "reminder",
                                              pending=st["pending"]))
            self.game.mark_reminded(st["telegram_id"], now)

    def run(self):
        me = self.tg.call("getMe")
        if me:
            print(f"Running as @{me.get('username')} ({self.config.bot_name})")
            if not self.username:
                self.username = me.get("username", "")
        while True:
            try:
                updates = self.tg.call(
                    "getUpdates", offset=self.offset, timeout=25,
                    allowed_updates=["message", "callback_query", "pre_checkout_query"],
                )
            except Exception as exc:  # transient network drop: retry, don't die
                print(f"[bot] polling error: {exc}", file=sys.stderr)
                time.sleep(5)
                continue
            if updates:
                for update in updates:
                    self.offset = update["update_id"] + 1
                    try:
                        if "message" in update:
                            self.handle_message(update["message"])
                        elif "callback_query" in update:
                            self.handle_callback(update["callback_query"])
                        elif "pre_checkout_query" in update:
                            self.handle_pre_checkout(update["pre_checkout_query"])
                    except Exception as exc:  # keep the bot alive on bad updates
                        print(f"[bot] update error: {exc}", file=sys.stderr)
            else:
                time.sleep(2)
            self.check_reminders()

# ============================ embedded webapp =======================
WEBAPP_ASSETS = {'index.html': ('text/html; charset=utf-8', '<!DOCTYPE html>\n<html lang="ar" dir="rtl">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no">\n<title>Nexora — مختبر الروبوتات</title>\n<link rel="stylesheet" href="style.css">\n<script src="https://telegram.org/js/telegram-web-app.js"></script>\n</head>\n<body>\n<div id="app">\n  <header class="topbar">\n    <div class="friends-chip" title="أصدقاء نشطون">\n      <span id="friendsCount">0</span><span class="chip-ico">👥</span>\n    </div>\n    <div class="balance-pill">\n      <span class="gem">◆</span>\n      <span id="balance" dir="ltr">0</span>\n      <span class="unit">GRAM</span>\n    </div>\n    <div class="rate-chip" title="الدخل اليومي">\n      <span dir="ltr" id="rateDay">0</span><span class="chip-sub">/يوم</span>\n    </div>\n  </header>\n\n  <div id="toast" class="toast" hidden></div>\n  <div id="loading" class="loading">جارٍ تحميل المختبر…</div>\n\n  <!-- ===================== المختبر ===================== -->\n  <main id="tab-lab" class="tab active">\n    <section class="stage">\n      <div class="robot-selector" id="robotSelector"></div>\n      <div class="stage-title" id="stageTitle">الروبوت 1 · المستوى 1</div>\n      <div class="robot-wrap" id="robotWrap">\n        <!-- Original inline SVG robot illustration -->\n        <svg id="robotSvg" viewBox="0 0 220 220" role="img" aria-label="روبوت">\n          <defs>\n            <linearGradient id="bodyGrad" x1="0" y1="0" x2="0" y2="1">\n              <stop offset="0" stop-color="#8b7cf6"/>\n              <stop offset="1" stop-color="#4c3fb8"/>\n            </linearGradient>\n            <linearGradient id="gemGrad" x1="0" y1="0" x2="1" y2="1">\n              <stop offset="0" stop-color="#7df3ff"/>\n              <stop offset="1" stop-color="#2b7fff"/>\n            </linearGradient>\n          </defs>\n          <ellipse cx="110" cy="202" rx="58" ry="9" fill="#1b1440" opacity=".65"/>\n          <line x1="110" y1="18" x2="110" y2="40" stroke="#c9b8ff" stroke-width="5" stroke-linecap="round"/>\n          <circle cx="110" cy="14" r="8" fill="url(#gemGrad)"/>\n          <rect x="34" y="72" width="16" height="34" rx="8" fill="#f4b860"/>\n          <rect x="170" y="72" width="16" height="34" rx="8" fill="#f4b860"/>\n          <rect x="48" y="38" width="124" height="92" rx="42" fill="url(#bodyGrad)"/>\n          <rect x="62" y="54" width="96" height="58" rx="28" fill="#171233"/>\n          <path d="M78 88 q10 -13 20 0" stroke="#7df3ff" stroke-width="6" fill="none" stroke-linecap="round"/>\n          <path d="M122 88 q10 -13 20 0" stroke="#7df3ff" stroke-width="6" fill="none" stroke-linecap="round"/>\n          <circle cx="110" cy="102" r="4" fill="#ff9de2"/>\n          <rect x="70" y="132" width="80" height="52" rx="24" fill="url(#bodyGrad)"/>\n          <path d="M110 142 l14 14 -14 14 -14 -14 z" fill="url(#gemGrad)"/>\n          <rect x="42" y="138" width="24" height="42" rx="12" fill="#5d4fd0" transform="rotate(14 54 159)"/>\n          <rect x="154" y="138" width="24" height="42" rx="12" fill="#5d4fd0" transform="rotate(-14 166 159)"/>\n          <rect x="82" y="184" width="18" height="14" rx="6" fill="#3a2f8f"/>\n          <rect x="120" y="184" width="18" height="14" rx="6" fill="#3a2f8f"/>\n        </svg>\n        <div class="locked-overlay" id="lockedOverlay" hidden>\n          <div class="lock-ico">🔒</div>\n          <p>هذا الروبوت مقفل.<br>ادعُ صديقاً نشطاً لفتحه.</p>\n        </div>\n      </div>\n    </section>\n\n    <section class="card robot-card">\n      <div class="robot-card-head">\n        <div class="robot-num" id="robotNum">1</div>\n        <div class="robot-meta">\n          <div class="robot-name" id="robotName">الروبوت 1</div>\n          <div class="robot-sub" id="robotSub">المستوى 1</div>\n        </div>\n        <div class="robot-rate">\n          <div dir="ltr" id="robotRate">0.001</div>\n          <div class="robot-sub">GRAM / يوم</div>\n        </div>\n      </div>\n      <div class="storage-row">\n        <span>المُجمَّع حالياً</span>\n        <span dir="ltr"><b id="robotPending">0</b> GRAM</span>\n      </div>\n      <div class="progress"><div class="progress-fill" id="storageFill"></div></div>\n      <div class="storage-note" id="storageNote">يمتلئ المخزن خلال 24 ساعة</div>\n      <button class="btn btn-upgrade" id="upgradeBtn">\n        <span class="gem">◆</span> ترقية · <span dir="ltr" id="upgradeCost">0.01</span> GRAM\n      </button>\n    </section>\n\n    <button class="btn btn-collect" id="collectBtn">\n      <span class="collect-label">اجمع من كل الروبوتات</span>\n      <span class="collect-amount" dir="ltr"><b id="collectAmount">0</b> GRAM</span>\n      <span class="collect-count" id="collectCount">🤖 ×1</span>\n    </button>\n  </main>\n\n  <!-- ===================== الأصدقاء ===================== -->\n  <main id="tab-friends" class="tab">\n    <h2 class="tab-title">👥 الأصدقاء</h2>\n    <section class="card">\n      <p class="muted">كل صديق نشط (يبدأ اللعبة ويجمع مرة واحدة على الأقل)\n      يفتح لك روبوتاً إضافياً، حتى 10 روبوتات.</p>\n      <div class="stat-row"><span>أصدقاء نشطون</span><b id="friendsActive">0</b></div>\n      <div class="stat-row"><span>روبوتاتك</span><b id="friendsRobots">1 / 10</b></div>\n      <div class="progress"><div class="progress-fill" id="unlockFill"></div></div>\n      <div class="storage-note" id="unlockNote"></div>\n      <label class="field-label" for="inviteLink">رابط دعوتك</label>\n      <div class="copy-row">\n        <input id="inviteLink" readonly dir="ltr" value="">\n        <button class="btn btn-small" id="copyInviteBtn">نسخ</button>\n      </div>\n      <button class="btn btn-collect" id="shareInviteBtn">مشاركة الدعوة في تيليغرام</button>\n    </section>\n  </main>\n\n  <!-- ===================== المحفظة ===================== -->\n  <main id="tab-wallet" class="tab">\n    <h2 class="tab-title">👛 المحفظة</h2>\n    <section class="card">\n      <h3>محفظة TON</h3>\n      <div id="walletCurrent" class="wallet-current muted">لم تُحفظ محفظة بعد.</div>\n      <label class="field-label" for="walletInput">عنوان محفظة TON</label>\n      <input id="walletInput" dir="ltr" placeholder="EQ… / UQ…" autocomplete="off">\n      <button class="btn btn-upgrade" id="saveWalletBtn">حفظ المحفظة</button>\n      <p class="muted small">إذا غيّرت محفظة محفوظة، تُقفل السحوبات 24 ساعة\n      لحماية حسابك.</p>\n      <div id="walletLock" class="lock-note" hidden></div>\n    </section>\n\n    <section class="card">\n      <h3>⭐ شحن GRAM بنجوم تيليغرام</h3>\n      <p class="muted small">اشترِ رصيد GRAM افتراضياً داخل اللعبة بنجوم\n      تيليغرام (Telegram Stars). الشحن يضيف نقاطاً افتراضية فقط.</p>\n      <div id="topupPacks"></div>\n    </section>\n\n    <section class="card">\n      <h3>سحب GRAM</h3>\n      <div class="stat-row"><span>رصيدك</span><b dir="ltr"><span id="walletBalance">0</span> GRAM</b></div>\n      <div class="stat-row"><span>الحد الأدنى للسحب</span><b dir="ltr"><span id="minWithdraw">0.01</span> GRAM</b></div>\n      <div class="stat-row"><span>رسوم الشبكة</span><b dir="ltr"><span id="withdrawFee">0.001</span> GRAM</b></div>\n      <label class="field-label" for="withdrawAmount">المبلغ (GRAM)</label>\n      <div class="copy-row">\n        <input id="withdrawAmount" type="number" step="0.001" min="0" dir="ltr" placeholder="0.01">\n        <button class="btn btn-small" id="maxWithdrawBtn">الأقصى</button>\n      </div>\n      <div class="storage-note" id="withdrawNet"></div>\n      <button class="btn btn-collect" id="withdrawBtn">طلب سحب</button>\n      <p class="muted small">السحب طلب يراجعه المشرف يدوياً؛ لا يُرسل أي مبلغ\n      تلقائياً. تُخصم رسوم الشبكة من المبلغ المطلوب.</p>\n    </section>\n  </main>\n\n  <!-- ===================== رتبة ===================== -->\n  <main id="tab-rank" class="tab">\n    <h2 class="tab-title">🏆 رتبة اللاعبين</h2>\n    <section class="card">\n      <ol id="leaderboard" class="leaderboard"></ol>\n      <p class="muted small" id="leaderboardEmpty" hidden>لا لاعبين بعد.</p>\n    </section>\n  </main>\n\n  <!-- ===================== معلومات ===================== -->\n  <main id="tab-info" class="tab">\n    <h2 class="tab-title">ℹ️ معلومات</h2>\n    <section class="card info-card">\n      <h3>كيف تعمل اللعبة؟</h3>\n      <ul>\n        <li>روبوتك الأول يجمع <b dir="ltr">0.001</b> GRAM في اليوم، ويمتلئ\n        مخزنه خلال 24 ساعة — اجمع كل يوم حتى لا يضيع الدخل.</li>\n        <li>ادعُ أصدقاء نشطين لفتح روبوتات إضافية، حتى 10 روبوتات.</li>\n        <li>ترقية الروبوت تبدأ من <b dir="ltr">0.01</b> GRAM وترفع مستواه\n        ودخله اليومي بصفة دائمة.</li>\n        <li>السحب يبدأ من <b dir="ltr">0.01</b> GRAM، مع رسوم شبكة\n        <b dir="ltr">0.001</b> GRAM تُخصم من المبلغ.</li>\n        <li>تغيير محفظة TON يقفل السحوبات 24 ساعة لحماية الحساب.</li>\n      </ul>\n      <h3>ملاحظة صدق مهمة</h3>\n      <p><b>GRAM هنا نقاط افتراضية داخل اللعبة، ليست عملة حقيقية</b> ولا\n      تضمن أي ربح. طلب السحب يراجعه المشرف يدوياً، ولا يوجد دفع تلقائي إلى\n      محفظة TON. لا تعتبر رصيدك مالاً حقيقياً.</p>\n    </section>\n  </main>\n\n  <nav class="bottom-nav">\n    <button data-tab="info"><span class="nav-ico">ℹ️</span>معلومات</button>\n    <button data-tab="wallet"><span class="nav-ico">👛</span>المحفظة</button>\n    <button data-tab="rank" class="nav-center"><span class="nav-ico">🏆</span>رتبة</button>\n    <button data-tab="friends"><span class="nav-ico">👥</span>الأصدقاء</button>\n    <button data-tab="lab" class="active"><span class="nav-ico">🤖</span>المختبر</button>\n  </nav>\n</div>\n<script src="app.js"></script>\n</body>\n</html>\n'), 'style.css': ('text/css; charset=utf-8', '/* Nexora Mini App — original dark neon lab theme, RTL Arabic. */\n* { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }\nhtml, body { margin: 0; padding: 0; }\nbody {\n  font-family: system-ui, "Segoe UI", Tahoma, Arial, sans-serif;\n  background:\n    radial-gradient(600px 320px at 50% -60px, #3b2a8f 0%, transparent 65%),\n    radial-gradient(420px 260px at 90% 30%, #123a6e 0%, transparent 60%),\n    #0b0820;\n  color: #f2efff;\n  min-height: 100vh;\n}\n#app { max-width: 520px; margin: 0 auto; padding: 10px 14px 96px; }\n\n/* ------------------------------------------------------------ top bar */\n.topbar {\n  display: flex; align-items: center; justify-content: space-between;\n  gap: 8px; padding: 6px 2px 12px;\n}\n.friends-chip, .rate-chip {\n  display: flex; align-items: center; gap: 5px;\n  background: rgba(38, 28, 92, .75); border: 1px solid #4a3aa8;\n  border-radius: 14px; padding: 7px 12px; font-weight: 700; font-size: 15px;\n}\n.chip-sub { font-size: 11px; color: #b9aef5; font-weight: 500; }\n.balance-pill {\n  display: flex; align-items: center; gap: 7px;\n  background: linear-gradient(90deg, #1d4ed8, #2563eb 55%, #1e40af);\n  border: 1px solid #60a5fa; border-radius: 999px;\n  padding: 8px 18px; font-size: 19px; font-weight: 800;\n  box-shadow: 0 0 18px rgba(59, 130, 246, .45);\n}\n.balance-pill .unit { font-size: 12px; color: #bfdbfe; }\n.gem { color: #7df3ff; }\n\n/* --------------------------------------------------------------- tabs */\n.tab { display: none; }\n.tab.active { display: block; animation: fade .18s ease; }\n@keyframes fade { from { opacity: .35; } to { opacity: 1; } }\n.tab-title { font-size: 20px; margin: 8px 2px 12px; }\n.loading { text-align: center; color: #b9aef5; padding: 26px 0; }\n.toast {\n  position: fixed; top: 14px; inset-inline: 16px; z-index: 50;\n  max-width: 488px; margin: 0 auto; text-align: center;\n  background: #241a5e; border: 1px solid #6d5df0; color: #fff;\n  border-radius: 14px; padding: 11px 14px; font-size: 14px;\n  box-shadow: 0 8px 28px rgba(0,0,0,.5);\n}\n.toast.error { background: #5e1a2e; border-color: #e0527a; }\n\n/* -------------------------------------------------------------- stage */\n.stage {\n  background:\n    linear-gradient(180deg, rgba(76, 63, 184, .28), rgba(23, 18, 51, .15) 70%),\n    repeating-linear-gradient(0deg, transparent 0 34px, rgba(125, 243, 255, .05) 34px 35px),\n    repeating-linear-gradient(90deg, transparent 0 34px, rgba(125, 243, 255, .05) 34px 35px);\n  border: 1px solid #3d2f96; border-radius: 22px;\n  padding: 12px 12px 4px; margin-bottom: 12px;\n}\n.robot-selector { display: flex; gap: 6px; justify-content: center; flex-wrap: wrap; }\n.robot-dot {\n  width: 38px; height: 38px; border-radius: 11px; border: 1px solid #4a3aa8;\n  background: #1c1450; color: #d9d2ff; font-weight: 800; font-size: 15px;\n  cursor: pointer; display: flex; align-items: center; justify-content: center;\n}\n.robot-dot.selected {\n  background: linear-gradient(180deg, #a78bfa, #7c5cf0); color: #fff;\n  border-color: #c4b5fd; box-shadow: 0 0 12px rgba(167, 139, 250, .7);\n}\n.robot-dot.locked { opacity: .55; font-size: 14px; }\n.stage-title { text-align: center; color: #cfc6ff; margin: 10px 0 2px; font-size: 14px; }\n.robot-wrap { position: relative; display: flex; justify-content: center; }\n#robotSvg { width: min(250px, 68vw); height: auto; animation: bob 3.2s ease-in-out infinite; }\n@keyframes bob { 0%, 100% { transform: translateY(0); } 50% { transform: translateY(-7px); } }\n.robot-wrap.is-locked #robotSvg { filter: grayscale(.85) brightness(.55); animation: none; }\n.locked-overlay {\n  position: absolute; inset: 0; display: flex; flex-direction: column;\n  align-items: center; justify-content: center; text-align: center; gap: 4px;\n}\n.locked-overlay .lock-ico { font-size: 40px; }\n.locked-overlay p { margin: 0; color: #e6e0ff; font-size: 14px; line-height: 1.6; }\n\n/* -------------------------------------------------------------- cards */\n.card {\n  background: rgba(28, 21, 74, .82); border: 1px solid #3d2f96;\n  border-radius: 20px; padding: 16px; margin-bottom: 12px;\n}\n.card h3 { margin: 0 0 10px; font-size: 16px; }\n.muted { color: #b9aef5; line-height: 1.7; }\n.small { font-size: 12.5px; }\n.robot-card-head { display: flex; align-items: center; gap: 12px; }\n.robot-num {\n  width: 52px; height: 52px; border-radius: 15px; flex: none;\n  background: linear-gradient(180deg, #c4b5fd, #8b7cf6); color: #241a5e;\n  display: flex; align-items: center; justify-content: center;\n  font-size: 24px; font-weight: 900;\n}\n.robot-meta { flex: 1; }\n.robot-name { font-weight: 800; font-size: 17px; }\n.robot-sub { color: #b9aef5; font-size: 12.5px; margin-top: 2px; }\n.robot-rate { text-align: left; font-weight: 800; color: #7df3ff; font-size: 17px; }\n.robot-rate .robot-sub { color: #b9aef5; font-weight: 500; }\n.storage-row {\n  display: flex; justify-content: space-between; margin: 16px 0 7px;\n  font-size: 14px; color: #d9d2ff;\n}\n.progress {\n  height: 9px; border-radius: 999px; background: #171233;\n  border: 1px solid #3d2f96; overflow: hidden;\n}\n.progress-fill {\n  height: 100%; width: 0%; border-radius: 999px;\n  background: linear-gradient(90deg, #2b7fff, #7df3ff, #a78bfa);\n  transition: width .5s ease;\n}\n.storage-note { color: #9d8ff2; font-size: 12.5px; margin-top: 7px; }\n.stat-row {\n  display: flex; justify-content: space-between; padding: 7px 0;\n  border-bottom: 1px dashed rgba(109, 93, 240, .3); font-size: 14.5px;\n}\n.stat-row:last-of-type { border-bottom: none; }\n.field-label { display: block; margin: 14px 0 6px; font-size: 13.5px; color: #cfc6ff; }\ninput {\n  width: 100%; padding: 12px 13px; border-radius: 13px; font-size: 15px;\n  background: #120d33; border: 1px solid #4a3aa8; color: #fff; outline: none;\n}\ninput:focus { border-color: #7df3ff; }\n.copy-row { display: flex; gap: 8px; }\n.copy-row input { flex: 1; min-width: 0; }\n.wallet-current {\n  word-break: break-all; background: #120d33; border: 1px solid #3d2f96;\n  border-radius: 13px; padding: 11px 13px; font-size: 13.5px;\n}\n.lock-note {\n  margin-top: 10px; background: rgba(224, 82, 122, .14);\n  border: 1px solid #e0527a; color: #ffd7e2; border-radius: 13px;\n  padding: 10px 13px; font-size: 13.5px; line-height: 1.6;\n}\n\n/* ------------------------------------------------------------ buttons */\n.btn {\n  width: 100%; border: none; cursor: pointer; border-radius: 16px;\n  padding: 15px 16px; font-size: 16.5px; font-weight: 800; color: #fff;\n  margin-top: 13px; font-family: inherit;\n}\n.btn:active { transform: scale(.985); }\n.btn:disabled { opacity: .45; cursor: not-allowed; transform: none; }\n.btn-upgrade {\n  background: linear-gradient(180deg, #ffd166, #f59e0b);\n  color: #4a2c00; box-shadow: 0 6px 18px rgba(245, 158, 11, .35);\n}\n.btn-upgrade .gem { color: #2563eb; }\n.btn-collect {\n  display: flex; align-items: center; justify-content: space-between; gap: 10px;\n  background: linear-gradient(90deg, #0ea5e9, #2563eb);\n  box-shadow: 0 8px 22px rgba(37, 99, 235, .45); text-align: right;\n}\n.btn-collect .collect-amount { font-size: 14px; color: #dbeafe; }\n.btn-collect .collect-count {\n  background: rgba(11, 8, 32, .35); border-radius: 999px; padding: 4px 11px;\n  font-size: 13.5px; flex: none;\n}\n.btn-small {\n  width: auto; margin-top: 0; padding: 0 18px; flex: none;\n  background: #3d2f96; font-size: 14.5px;\n}\n\n/* --------------------------------------------------------- leaderboard */\n.leaderboard { list-style: none; margin: 0; padding: 0; }\n.leaderboard li {\n  display: flex; align-items: center; gap: 11px; padding: 10px 8px;\n  border-bottom: 1px dashed rgba(109, 93, 240, .3); font-size: 14.5px;\n}\n.leaderboard li:last-child { border-bottom: none; }\n.leaderboard li.me {\n  background: rgba(59, 130, 246, .16); border-radius: 13px;\n  border: 1px solid #2563eb;\n}\n.lb-rank { width: 34px; text-align: center; font-weight: 900; color: #ffd166; flex: none; }\n.lb-name { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }\n.lb-robots { color: #b9aef5; font-size: 12.5px; }\n.lb-balance { font-weight: 800; color: #7df3ff; }\n\n.info-card ul { margin: 0 0 14px; padding-inline-start: 20px; line-height: 1.9; }\n.info-card p { line-height: 1.85; margin: 0; }\n\n/* ---------------------------------------------------------- bottom nav */\n.bottom-nav {\n  position: fixed; bottom: 0; inset-inline: 0; z-index: 40;\n  max-width: 520px; margin: 0 auto;\n  display: flex; background: rgba(16, 11, 46, .96);\n  border-top: 1px solid #3d2f96; padding: 7px 6px calc(7px + env(safe-area-inset-bottom));\n}\n.bottom-nav button {\n  flex: 1; background: none; border: none; cursor: pointer; color: #b9aef5;\n  font-family: inherit; font-size: 12px; font-weight: 700;\n  display: flex; flex-direction: column; align-items: center; gap: 3px;\n  padding: 7px 2px; border-radius: 14px;\n}\n.bottom-nav .nav-ico { font-size: 20px; line-height: 1; }\n.bottom-nav button.active { background: #2b1f73; color: #fff; }\n.bottom-nav .nav-center .nav-ico {\n  background: radial-gradient(circle at 50% 35%, #6d5df0, #3d2f96);\n  border: 2px solid #a78bfa; border-radius: 50%;\n  width: 46px; height: 46px; display: flex; align-items: center;\n  justify-content: center; margin-top: -22px; font-size: 21px;\n  box-shadow: 0 6px 16px rgba(109, 93, 240, .55);\n}\n.topup-pack { margin-top: 9px; }\n'), 'app.js': ('application/javascript; charset=utf-8', '/* Nexora Mini App frontend — original code.\n   Talks to server.py JSON API; auth via Telegram WebApp initData header. */\n(function () {\n  "use strict";\n  var tg = window.Telegram && window.Telegram.WebApp ? window.Telegram.WebApp : null;\n  if (tg) { tg.ready(); tg.expand(); }\n\n  var state = null;\n  var selectedRobot = 1;\n  var stateFetchedAt = 0;\n  var toastTimer = null;\n\n  var $ = function (id) { return document.getElementById(id); };\n\n  function fmt(n) {\n    if (n === null || n === undefined || isNaN(n)) return "0";\n    var s = Number(n).toFixed(8);\n    if (s.indexOf(".") >= 0) s = s.replace(/0+$/, "").replace(/\\.$/, "");\n    return s === "-0" ? "0" : s;\n  }\n\n  function toast(msg, isError) {\n    var el = $("toast");\n    el.textContent = msg;\n    el.className = "toast" + (isError ? " error" : "");\n    el.hidden = false;\n    clearTimeout(toastTimer);\n    toastTimer = setTimeout(function () { el.hidden = true; }, 3400);\n    if (tg && tg.HapticFeedback) {\n      tg.HapticFeedback.notificationOccurred(isError ? "error" : "success");\n    }\n  }\n\n  var ERRORS = {\n    nothing_to_collect: "لا يوجد شيء للجمع بعد، انتظر قليلاً.",\n    insufficient_balance: "رصيدك غير كافٍ.",\n    robot_locked: "هذا الروبوت مقفل. ادعُ صديقاً نشطاً لفتحه.",\n    invalid_wallet: "عنوان محفظة TON غير صالح.",\n    wallet_not_set: "احفظ محفظة TON أولاً.",\n    wallet_locked: "السحوبات مقفلة 24 ساعة بعد تغيير المحفظة.",\n    below_min_withdrawal: "المبلغ أقل من الحد الأدنى للسحب.",\n    withdrawal_already_pending: "لديك طلب سحب معلّق بالفعل.",\n    unauthorized: "تعذّر التحقق من حساب تيليغرام. افتح اللعبة من البوت.",\n    stars_not_configured: "الشحن بالنجوم غير مفعّل على الخادم بعد.",\n    unknown_pack: "باقة شحن غير معروفة."\n  };\n\n  function headers() {\n    var h = { "Content-Type": "application/json" };\n    if (tg && tg.initData) h["X-Telegram-Init-Data"] = tg.initData;\n    else h["X-Dev-User-Id"] = "1"; // accepted only when server DEV_MODE=1\n    return h;\n  }\n\n  function startParam() {\n    if (tg && tg.initDataUnsafe && tg.initDataUnsafe.start_param) {\n      return tg.initDataUnsafe.start_param;\n    }\n    var m = /[?&]startapp=([^&]+)/.exec(location.search);\n    return m ? decodeURIComponent(m[1]) : null;\n  }\n\n  function api(path, body) {\n    var opts = { method: body ? "POST" : "GET", headers: headers() };\n    if (body) {\n      body.startParam = startParam();\n      opts.body = JSON.stringify(body);\n    }\n    return fetch(path, opts).then(function (r) {\n      return r.json().catch(function () { return { ok: false, error: "bad_response" }; })\n        .then(function (data) {\n          if (!r.ok || data.ok === false) {\n            throw new Error(ERRORS[data.error] || "حدث خطأ، حاول مرة أخرى.");\n          }\n          return data;\n        });\n    });\n  }\n\n  function applyState(data) {\n    if (data.state) {\n      state = data.state;\n      stateFetchedAt = Date.now();\n      $("loading").hidden = true;\n      render();\n    }\n  }\n\n  function refresh() {\n    return api("/api/state").then(applyState).catch(function (e) {\n      $("loading").textContent = e.message;\n      toast(e.message, true);\n    });\n  }\n\n  /* Live-tick pending amounts between server polls (display only). */\n  function livePending(robot) {\n    if (!robot.unlocked) return 0;\n    var elapsed = (Date.now() - stateFetchedAt) / 1000;\n    var gained = robot.rate_per_day / 86400 * elapsed;\n    return Math.min(robot.capacity, robot.pending + gained);\n  }\n  function liveTotalPending() {\n    if (!state) return 0;\n    return state.robots_detail.reduce(function (sum, r) { return sum + livePending(r); }, 0);\n  }\n\n  function timeToFull(robot) {\n    var pending = livePending(robot);\n    if (pending >= robot.capacity - 1e-12) return "المخزن ممتلئ — اجمع الآن!";\n    var seconds = (robot.capacity - pending) / (robot.rate_per_day / 86400);\n    var h = Math.floor(seconds / 3600);\n    var m = Math.floor((seconds % 3600) / 60);\n    return "يمتلئ المخزن خلال " + h + " س " + m + " د";\n  }\n\n  function currentRobot() {\n    if (!state) return null;\n    for (var i = 0; i < state.robots_detail.length; i++) {\n      if (state.robots_detail[i].index === selectedRobot) return state.robots_detail[i];\n    }\n    return state.robots_detail[0];\n  }\n\n  function render() {\n    if (!state) return;\n    $("balance").textContent = fmt(state.balance);\n    $("rateDay").textContent = fmt(state.rate_per_day);\n    $("friendsCount").textContent = state.active_referrals;\n\n    /* robot selector 1..10 */\n    var sel = $("robotSelector");\n    sel.innerHTML = "";\n    state.robots_detail.forEach(function (r) {\n      var b = document.createElement("button");\n      b.className = "robot-dot" + (r.index === selectedRobot ? " selected" : "")\n        + (r.unlocked ? "" : " locked");\n      b.textContent = r.unlocked ? String(r.index) : "🔒";\n      b.setAttribute("aria-label", "الروبوت " + r.index);\n      b.onclick = function () { selectedRobot = r.index; render(); };\n      sel.appendChild(b);\n    });\n\n    var robot = currentRobot();\n    $("stageTitle").textContent = "الروبوت " + robot.index + " · المستوى " + robot.level\n      + (robot.unlocked ? "" : " · مقفل");\n    $("robotWrap").className = "robot-wrap" + (robot.unlocked ? "" : " is-locked");\n    $("lockedOverlay").hidden = robot.unlocked;\n    /* subtle hue shift per robot, original artwork stays the same */\n    $("robotSvg").style.filter = robot.unlocked\n      ? "hue-rotate(" + ((robot.index - 1) * 28) + "deg)" : "";\n\n    $("robotNum").textContent = robot.index;\n    $("robotName").textContent = "الروبوت " + robot.index;\n    $("robotSub").textContent = "المستوى " + robot.level\n      + (robot.unlocked ? "" : " · يحتاج صديقاً نشطاً");\n    $("robotRate").textContent = fmt(robot.rate_per_day);\n    $("upgradeCost").textContent = fmt(robot.upgrade_cost);\n    $("upgradeBtn").disabled = !robot.unlocked || state.balance < robot.upgrade_cost;\n    renderLive();\n\n    $("collectCount").textContent = "🤖 ×" + state.robots;\n    $("collectBtn").disabled = liveTotalPending() <= 0;\n\n    /* friends */\n    $("friendsActive").textContent = state.active_referrals;\n    $("friendsRobots").textContent = state.robots + " / " + state.max_robots;\n    $("unlockFill").style.width = (state.robots / state.max_robots * 100) + "%";\n    $("unlockNote").textContent = state.robots >= state.max_robots\n      ? "فتحت كل الروبوتات 🎉"\n      : "صديق نشط واحد يفتح الروبوت " + (state.robots + 1) + ".";\n    if (state.invite_link) $("inviteLink").value = state.invite_link;\n\n    /* wallet */\n    $("walletBalance").textContent = fmt(state.balance);\n    $("minWithdraw").textContent = fmt(state.min_withdrawal);\n    $("withdrawFee").textContent = fmt(state.withdrawal_fee);\n    var wc = $("walletCurrent");\n    if (state.ton_wallet) {\n      wc.textContent = state.ton_wallet;\n      wc.setAttribute("dir", "ltr");\n      if (!$("walletInput").value) $("walletInput").value = state.ton_wallet;\n    } else {\n      wc.textContent = "لم تُحفظ محفظة بعد.";\n      wc.removeAttribute("dir");\n    }\n    var lock = $("walletLock");\n    if (state.withdrawal_locked_until) {\n      var until = new Date(state.withdrawal_locked_until * 1000);\n      lock.hidden = false;\n      lock.textContent = "🔒 السحوبات مقفلة حتى " + until.toLocaleString("ar")\n        + " بسبب تغيير المحفظة.";\n    } else {\n      lock.hidden = true;\n    }\n    renderTopupPacks();\n    updateWithdrawNet();\n  }\n\n  function renderLive() {\n    if (!state) return;\n    var robot = currentRobot();\n    var pending = livePending(robot);\n    $("robotPending").textContent = fmt(pending);\n    $("storageFill").style.width =\n      (robot.capacity > 0 ? pending / robot.capacity * 100 : 0) + "%";\n    $("storageNote").textContent = robot.unlocked\n      ? timeToFull(robot) : "ادعُ صديقاً نشطاً لفتح هذا الروبوت.";\n    $("collectAmount").textContent = fmt(liveTotalPending());\n  }\n\n  function renderTopupPacks() {\n    var wrap = $("topupPacks");\n    if (!wrap || !state.star_packs) return;\n    wrap.innerHTML = "";\n    state.star_packs.forEach(function (pack) {\n      var b = document.createElement("button");\n      b.className = "btn btn-upgrade topup-pack";\n      b.innerHTML = "⭐ " + pack.stars + " نجمة · <span dir=\\"ltr\\">"\n        + fmt(pack.gram) + "</span> GRAM";\n      b.onclick = function () { topup(pack.stars); };\n      wrap.appendChild(b);\n    });\n  }\n\n  function topup(stars) {\n    api("/api/topup", { stars: stars }).then(function (data) {\n      if (!data.invoice_link) throw new Error("تعذّر إنشاء فاتورة النجوم.");\n      if (tg && tg.openInvoice) {\n        tg.openInvoice(data.invoice_link, function (status) {\n          if (status === "paid") {\n            toast("تم الدفع ⭐ سيُضاف الرصيد خلال لحظات.");\n            setTimeout(refresh, 1500);\n            setTimeout(refresh, 4000);\n          } else if (status === "failed") {\n            toast("فشل الدفع بالنجوم.", true);\n          }\n        });\n      } else {\n        window.open(data.invoice_link, "_blank");\n      }\n    }).catch(function (e) { toast(e.message, true); });\n  }\n\n  function updateWithdrawNet() {\n    if (!state) return;\n    var amount = parseFloat($("withdrawAmount").value);\n    var note = $("withdrawNet");\n    if (!amount || amount <= 0) {\n      note.textContent = "يتبقى " + fmt(Math.max(0, state.min_withdrawal - state.balance))\n        + " GRAM حتى تتمكن من السحب." ;\n      if (state.balance >= state.min_withdrawal) note.textContent = "";\n      return;\n    }\n    var net = amount - state.withdrawal_fee;\n    note.textContent = "ستصلك " + fmt(Math.max(0, net)) + " GRAM بعد خصم رسوم الشبكة "\n      + fmt(state.withdrawal_fee) + " GRAM (بعد موافقة المشرف).";\n  }\n\n  /* ------------------------------------------------------------ actions */\n  $("collectBtn").onclick = function () {\n    api("/api/collect", {}).then(function (data) {\n      applyState(data);\n      toast("جمعت " + fmt(data.result.amount) + " GRAM ✅");\n    }).catch(function (e) { toast(e.message, true); });\n  };\n\n  $("upgradeBtn").onclick = function () {\n    api("/api/upgrade", { robot: selectedRobot }).then(function (data) {\n      applyState(data);\n      toast("ترقّى الروبوت " + data.result.index + " إلى المستوى "\n        + data.result.level + " 🚀");\n    }).catch(function (e) { toast(e.message, true); });\n  };\n\n  $("copyInviteBtn").onclick = function () {\n    var link = $("inviteLink").value;\n    if (!link) return toast("رابط الدعوة غير متاح بعد.", true);\n    if (navigator.clipboard) {\n      navigator.clipboard.writeText(link).then(function () { toast("نُسخ رابط الدعوة 📋"); });\n    } else {\n      $("inviteLink").select();\n      document.execCommand("copy");\n      toast("نُسخ رابط الدعوة 📋");\n    }\n  };\n\n  $("shareInviteBtn").onclick = function () {\n    var link = $("inviteLink").value;\n    if (!link) return toast("رابط الدعوة غير متاح بعد.", true);\n    var share = "https://t.me/share/url?url=" + encodeURIComponent(link)\n      + "&text=" + encodeURIComponent("انضم إلى مختبر الروبوتات واجمع GRAM كل يوم 🤖");\n    if (tg && tg.openTelegramLink) tg.openTelegramLink(share);\n    else window.open(share, "_blank");\n  };\n\n  $("saveWalletBtn").onclick = function () {\n    var address = $("walletInput").value.trim();\n    if (!address) return toast("أدخل عنوان محفظة TON.", true);\n    api("/api/wallet", { address: address }).then(function (data) {\n      applyState(data);\n      toast(data.result.changed\n        ? "غُيّرت المحفظة. السحوبات مقفلة 24 ساعة 🔒"\n        : "حُفظت المحفظة ✅");\n    }).catch(function (e) { toast(e.message, true); });\n  };\n\n  $("maxWithdrawBtn").onclick = function () {\n    if (state) { $("withdrawAmount").value = fmt(state.balance); updateWithdrawNet(); }\n  };\n  $("withdrawAmount").addEventListener("input", updateWithdrawNet);\n\n  $("withdrawBtn").onclick = function () {\n    var amount = parseFloat($("withdrawAmount").value);\n    if (!amount || amount <= 0) return toast("أدخل مبلغ السحب.", true);\n    api("/api/withdraw", { amount: amount }).then(function (data) {\n      applyState(data);\n      $("withdrawAmount").value = "";\n      toast("أُنشئ طلب سحب #" + data.result.id + " بمبلغ "\n        + fmt(data.result.amount) + " GRAM، بانتظار المراجعة 🕐");\n    }).catch(function (e) { toast(e.message, true); });\n  };\n\n  /* --------------------------------------------------------------- tabs */\n  var navButtons = document.querySelectorAll(".bottom-nav button");\n  navButtons.forEach(function (btn) {\n    btn.onclick = function () {\n      navButtons.forEach(function (b) { b.classList.remove("active"); });\n      btn.classList.add("active");\n      document.querySelectorAll(".tab").forEach(function (t) {\n        t.classList.remove("active");\n      });\n      $("tab-" + btn.dataset.tab).classList.add("active");\n      if (btn.dataset.tab === "rank") loadLeaderboard();\n      if (btn.dataset.tab === "lab") refresh();\n    };\n  });\n\n  function loadLeaderboard() {\n    api("/api/leaderboard").then(function (data) {\n      var list = $("leaderboard");\n      list.innerHTML = "";\n      $("leaderboardEmpty").hidden = data.leaderboard.length > 0;\n      var medals = ["🥇", "🥈", "🥉"];\n      data.leaderboard.forEach(function (entry) {\n        var li = document.createElement("li");\n        if (entry.is_me) li.className = "me";\n        var name = entry.first_name || entry.username || ("لاعب " + entry.telegram_id);\n        li.innerHTML =\n          "<span class=\\"lb-rank\\">" + (medals[entry.rank - 1] || entry.rank) + "</span>"\n          + "<span class=\\"lb-name\\"></span>"\n          + "<span class=\\"lb-robots\\">🤖 ×" + entry.robots + "</span>"\n          + "<span class=\\"lb-balance\\" dir=\\"ltr\\">" + fmt(entry.balance) + " GRAM</span>";\n        li.querySelector(".lb-name").textContent = name + (entry.is_me ? " (أنت)" : "");\n        list.appendChild(li);\n      });\n    }).catch(function (e) { toast(e.message, true); });\n  }\n\n  setInterval(renderLive, 1000);\n  setInterval(refresh, 30000);\n  refresh();\n})();\n')}

# ============================ mini app server =======================

BOT_TOKEN = os.environ.get("BOT_TOKEN", "").strip()
BOT_USERNAME = os.environ.get("BOT_USERNAME", "").strip().lstrip("@")
DEV_MODE = os.environ.get("DEV_MODE", "").strip() == "1"

_config = Config(
    bot_name=os.environ.get("BOT_NAME", "Nexora"),
    base_rate_per_robot_day=float(os.environ.get("BASE_RATE", "0.001")),
    min_withdrawal=float(os.environ.get("MIN_WITHDRAWAL", "0.01")),
    star_packs=parse_star_packs(os.environ.get("STAR_PACKS")),
)
game = Game(os.environ.get("DB_PATH", "nexora.db"), _config)


# --------------------------------------------------------------------- auth
def validate_init_data(init_data: str, bot_token: str) -> dict | None:
    """Validate Telegram WebApp initData (official HMAC scheme).

    Returns the parsed fields (with ``user`` decoded from JSON) or None.
    """
    if not init_data or not bot_token:
        return None
    try:
        pairs = dict(parse_qsl(init_data, keep_blank_values=True))
    except ValueError:
        return None
    received_hash = pairs.pop("hash", None)
    if not received_hash:
        return None
    data_check = "\n".join(f"{k}={pairs[k]}" for k in sorted(pairs))
    secret = hmac.new(b"WebAppData", bot_token.encode(), hashlib.sha256).digest()
    expected = hmac.new(secret, data_check.encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected, received_hash):
        return None
    # Reject very stale initData (Telegram recommends checking auth_date).
    try:
        auth_date = int(pairs.get("auth_date", "0"))
    except ValueError:
        return None
    if auth_date and time.time() - auth_date > 24 * 60 * 60:
        return None
    if "user" in pairs:
        try:
            pairs["user"] = json.loads(pairs["user"])
        except json.JSONDecodeError:
            return None
    return pairs


def parse_referrer(start_param: str | None) -> int | None:
    if start_param and start_param.startswith("ref_"):
        try:
            return int(start_param[4:])
        except ValueError:
            return None
    return None


class Handler(BaseHTTPRequestHandler):
    server_version = "Nexora/1.0"

    # ------------------------------------------------------------ plumbing
    def log_message(self, fmt, *args):  # keep logs short, no headers/tokens
        sys.stderr.write("%s %s\n" % (self.command, self.path.split("?")[0]))

    def _send_json(self, payload: dict, status: int = 200):
        body = json.dumps(payload, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> dict:
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = 0
        if length <= 0 or length > 64 * 1024:
            return {}
        try:
            data = json.loads(self.rfile.read(length).decode() or "{}")
            return data if isinstance(data, dict) else {}
        except (json.JSONDecodeError, UnicodeDecodeError):
            return {}

    def _authenticate(self, body: dict) -> int | None:
        """Resolve the player id, creating the account on first sight."""
        init_data = self.headers.get("X-Telegram-Init-Data") or body.get("initData", "")
        fields = validate_init_data(init_data, BOT_TOKEN)
        if fields and isinstance(fields.get("user"), dict):
            user = fields["user"]
            user_id = user.get("id")
            if isinstance(user_id, int):
                start_param = fields.get("start_param") or body.get("startParam")
                game.ensure_user(
                    user_id,
                    user.get("first_name", ""),
                    user.get("username", ""),
                    referred_by=parse_referrer(start_param),
                )
                return user_id
        if DEV_MODE:
            dev_id = self.headers.get("X-Dev-User-Id") or body.get("devUserId")
            try:
                user_id = int(dev_id)
            except (TypeError, ValueError):
                return None
            game.ensure_user(user_id, "Dev", "dev",
                             referred_by=parse_referrer(body.get("startParam")))
            return user_id
        return None

    def _state_payload(self, user_id: int) -> dict:
        state = game.status(user_id)
        state["invite_link"] = (
            f"https://t.me/{BOT_USERNAME}?start=ref_{user_id}" if BOT_USERNAME else None
        )
        state["bot_name"] = _config.bot_name
        state["star_packs"] = [
            {"stars": stars, "gram": gram} for stars, gram in _config.star_packs
        ]
        return {"ok": True, "state": state}

    # --------------------------------------------------------------- routes
    def do_GET(self):
        path = urlparse(self.path).path
        if path == "/api/state":
            user_id = self._authenticate({})
            if user_id is None:
                return self._send_json({"ok": False, "error": "unauthorized"}, 401)
            return self._send_json(self._state_payload(user_id))
        if path == "/api/leaderboard":
            user_id = self._authenticate({})
            if user_id is None:
                return self._send_json({"ok": False, "error": "unauthorized"}, 401)
            board = game.leaderboard(limit=20)
            for entry in board:
                entry["is_me"] = entry["telegram_id"] == user_id
            return self._send_json({"ok": True, "leaderboard": board})
        if path.startswith("/api/"):
            return self._send_json({"ok": False, "error": "not_found"}, 404)
        return self._serve_static(path)

    def do_POST(self):
        path = urlparse(self.path).path
        if not path.startswith("/api/"):
            return self._send_json({"ok": False, "error": "not_found"}, 404)
        body = self._read_json()
        user_id = self._authenticate(body)
        if user_id is None:
            return self._send_json({"ok": False, "error": "unauthorized"}, 401)
        try:
            if path == "/api/collect":
                result = game.collect(user_id)
                payload = self._state_payload(user_id)
                payload["result"] = {
                    "amount": result["amount"], "balance": result["balance"]}
                return self._send_json(payload)
            if path == "/api/upgrade":
                result = game.upgrade_robot(user_id, int(body.get("robot", 0)))
                payload = self._state_payload(user_id)
                payload["result"] = result
                return self._send_json(payload)
            if path == "/api/wallet":
                result = game.set_wallet(user_id, str(body.get("address", "")))
                payload = self._state_payload(user_id)
                payload["result"] = result
                return self._send_json(payload)
            if path == "/api/topup":
                return self._create_topup_invoice(user_id, body)
            if path == "/api/withdraw":
                result = game.request_withdrawal(user_id, float(body.get("amount", 0)))
                payload = self._state_payload(user_id)
                payload["result"] = result
                return self._send_json(payload)
        except GameError as err:
            return self._send_json({"ok": False, "error": err.code}, 400)
        except (TypeError, ValueError):
            return self._send_json({"ok": False, "error": "bad_request"}, 400)
        return self._send_json({"ok": False, "error": "not_found"}, 404)


    def _create_topup_invoice(self, user_id: int, body: dict):
        """Create a Telegram Stars invoice link for the Mini App to open
        with Telegram.WebApp.openInvoice. Crediting happens in bot.py on
        successful_payment (idempotent by charge id)."""
        try:
            stars = int(body.get("stars", 0))
        except (TypeError, ValueError):
            return self._send_json({"ok": False, "error": "unknown_pack"}, 400)
        gram = game.star_pack(stars)
        if gram is None:
            return self._send_json({"ok": False, "error": "unknown_pack"}, 400)
        if not BOT_TOKEN:
            return self._send_json(
                {"ok": False, "error": "stars_not_configured"}, 503)
        import urllib.request
        payload = json.dumps({
            "title": "شحن GRAM",
            "description": f"{gram:.6g} GRAM افتراضي داخل لعبة Nexora",
            "payload": f"topup:{stars}:{gram}",
            "currency": "XTR",
            "prices": [{"label": f"{gram:.6g} GRAM", "amount": stars}],
        }).encode()
        request = urllib.request.Request(
            f"https://api.telegram.org/bot{BOT_TOKEN}/createInvoiceLink",
            data=payload, headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(request, timeout=15) as response:
                result = json.loads(response.read().decode())
        except Exception:
            return self._send_json(
                {"ok": False, "error": "stars_not_configured"}, 502)
        if not result.get("ok"):
            return self._send_json(
                {"ok": False, "error": "stars_not_configured"}, 502)
        return self._send_json({"ok": True, "invoice_link": result["result"],
                                "stars": stars, "gram": gram})

    def _serve_static(self, path: str):
        if path in ("/", ""):
            path = "/index.html"
        asset = WEBAPP_ASSETS.get(path.lstrip("/"))
        if asset is None:
            return self._send_json({"ok": False, "error": "not_found"}, 404)
        content_type, text = asset
        data = text.encode()
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        self.wfile.write(data)

def serve_main():
    if not BOT_TOKEN and not DEV_MODE:
        sys.exit("BOT_TOKEN is required (or DEV_MODE=1 for local testing only).")
    host = os.environ.get("HOST", "0.0.0.0")
    port = int(os.environ.get("PORT", "8080"))
    server = ThreadingHTTPServer((host, port), Handler)
    print(f"Nexora Mini App on http://{host}:{port} "
          f"(dev_mode={DEV_MODE}, bot=@{BOT_USERNAME or '?'})")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass

# --------------------------------------------------------------------- main
def _prepare_env() -> None:
    if not os.environ.get("MINIAPP_URL") and os.environ.get("RENDER_EXTERNAL_URL"):
        os.environ["MINIAPP_URL"] = os.environ["RENDER_EXTERNAL_URL"].rstrip("/")
    os.environ.setdefault("HOST", "0.0.0.0")
    os.environ.setdefault("PORT", "8080")
    os.environ.setdefault("BOT_NAME", "Nexora")


def main() -> None:
    _prepare_env()
    token = os.environ.get("BOT_TOKEN", "").strip()
    if not token and not DEV_MODE:
        sys.exit("BOT_TOKEN is required (or DEV_MODE=1 for local testing only).")
    if token:
        def run_bot() -> None:
            try:
                Bot().run()
            except Exception as exc:  # keep HTTP alive if polling dies
                print(f"[app] bot polling stopped: {exc}", file=sys.stderr)
        threading.Thread(target=run_bot, name="telegram-bot", daemon=True).start()
        print("[app] Nexora bot polling started in background thread")
    else:
        print("[app] DEV_MODE without BOT_TOKEN: HTTP server only")
    if os.environ.get("AUTO_PAYOUT", "").strip() == "1":
        threading.Thread(target=lambda: payout_main(["--loop", "60"]),
                         name="payout-queue", daemon=True).start()
        print("[app] automatic payout queue thread started")
    serve_main()  # blocks serving 0.0.0.0:$PORT


if __name__ == "__main__":
    main()
