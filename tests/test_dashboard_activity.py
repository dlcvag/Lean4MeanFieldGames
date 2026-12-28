"""Tests for the dashboard's activity series in `tools/dashboard/history.py`: the worktree and
branch samples, merges per day and audits per day. Temporary Git repositories; no Lean, no network."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools" / "dashboard"))
import history  # noqa: E402

ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
       "GIT_COMMITTER_EMAIL": "t@t", "PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin",
       "HOME": os.environ.get("HOME", "/tmp"), "GIT_CONFIG_NOSYSTEM": "1"}


def git(root: Path, *args: str, when: str = "2026-11-01T10:00:00+00:00") -> str:
    env = {**ENV, "GIT_AUTHOR_DATE": when, "GIT_COMMITTER_DATE": when}
    return subprocess.run(["git", *args], cwd=root, check=True, capture_output=True, text=True,
                          env=env).stdout


def commit(root: Path, name: str, msg: str, when: str) -> None:
    (root / name).write_text(msg + "\n")
    git(root, "add", "-A", when=when)
    git(root, "commit", "-q", "-m", msg, when=when)


def repo(tmp: str) -> Path:
    root = Path(tmp) / "repo"
    root.mkdir()
    git(root, "init", "-q", "-b", "main")
    commit(root, "a.txt", "feat(x): first", "2026-11-01T10:00:00+00:00")
    return root


def isolated(tmp: str, samples: Path | None = None):
    """Keep `compute` away from the real cache and samples file."""
    return (mock.patch.object(history, "CACHE", Path(tmp) / "cache"),
            mock.patch.object(history, "SAMPLES", samples or Path(tmp) / "none.jsonl"))


class Merges(unittest.TestCase):
    def test_kind(self):
        self.assertEqual(history.merge_kind("chore(land): merge work/X"), "landings")
        self.assertEqual(history.merge_kind("chore(land): merge tools/y"), "landings")
        self.assertEqual(history.merge_kind("Merge branch tools/x"), "other")
        self.assertEqual(history.merge_kind("chore(batch): merge work/Y"), "other")

    def test_first_parent_merges_per_day(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = repo(tmp)
            day2 = "2026-11-02T10:00:00+00:00"
            for branch, subject in (("work/A", "chore(land): merge work/A"),
                                    ("tools/b", "Merge branch tools/b")):
                git(root, "checkout", "-q", "-b", branch, when=day2)
                commit(root, branch.replace("/", "-") + ".txt", "feat: " + branch, day2)
                git(root, "checkout", "-q", "main", when=day2)
                git(root, "merge", "-q", "--no-ff", "-m", subject, branch, when=day2)
            commit(root, "b.txt", "chore(land): update records", day2)  # a landing, not a merge
            a, b = isolated(tmp)
            with a, b:
                days = {d["day"]: d for d in history.compute(root)["days"]}
            self.assertEqual(days["2026-11-01"]["merges"], {})
            self.assertEqual(days["2026-11-02"]["merges"], {"landings": 1, "other": 1})
            # The branches' own commits are not on main's first-parent line.
            self.assertEqual(days["2026-11-02"]["commits"], {"landings": 2, "other": 1})


class Audits(unittest.TestCase):
    def test_counting(self):
        stamp = "2026-11-02T12:00:00+00:00"
        recs = [{"kind": "agent", "system": "codex", "date": stamp},
                {"kind": "agent", "system": "codex", "date": stamp},
                {"kind": "agent", "system": "claude", "date": stamp},
                {"kind": "agent", "system": "someone", "date": stamp},
                {"kind": "objection", "system": "antigravity", "date": stamp},
                {"kind": "human", "by": "x", "date": stamp},
                {"kind": "reaudit", "date": stamp},
                {"kind": "agent", "system": "codex", "date": "not a date"},
                "not a record"]
        self.assertEqual(history.audit_counts(recs),
                         {history.local_day(stamp): {"audits": {"codex": 2, "claude": 1, "other": 1},
                                                     "objections": {"antigravity": 1}}})

    def test_from_main_by_record_date(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = repo(tmp)
            # Records dated on day 1, at the time of day 1's commit, committed on day 2.
            stamp = "2026-11-01T10:00:00+00:00"
            (root / "reviews").mkdir()
            (root / "reviews" / "N.json").write_text(json.dumps([
                {"kind": "agent", "system": "codex", "date": stamp},
                {"kind": "objection", "system": "claude", "date": stamp},
                {"kind": "human", "by": "x", "date": stamp}]))
            (root / "reviews" / "M.json").write_text(json.dumps(
                {"kind": "agent", "system": "antigravity", "date": stamp}))
            (root / "reviews" / "N.comparison.md").write_text("text\n")
            commit(root, "c.txt", "chore(reviews): record audits", "2026-11-02T10:00:00+00:00")
            a, b = isolated(tmp)
            with a, b:
                h = history.compute(root)
            days = {d["day"]: d for d in h["days"]}
            first = days[history.local_day(stamp)]
            self.assertEqual(first["audits"], {"codex": 1, "antigravity": 1})
            self.assertEqual(first["objections"], {"claude": 1})
            self.assertEqual(sum(sum(d["audits"].values()) for d in h["days"]), 2)
            header, row = history.to_csv(h).splitlines()[:2]
            cols = dict(zip(header.split(","), row.split(",")))
            self.assertEqual(cols["audits_codex"], "1")
            self.assertEqual(cols["objections_claude"], "1")
            self.assertEqual(cols["worktrees"], "")


class Samples(unittest.TestCase):
    def test_take_sample(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = repo(tmp)
            git(root, "branch", "merged")
            git(root, "checkout", "-q", "-b", "ahead")
            commit(root, "x.txt", "feat: ahead", "2026-11-02T10:00:00+00:00")
            git(root, "checkout", "-q", "main")
            git(root, "worktree", "add", "-q", str(Path(tmp) / "wt"), "merged")
            self.assertEqual(history.take_sample(root),
                             {"worktrees": 1, "branches": 2, "unmerged_branches": 1})

    def test_one_per_hour_and_daily_max(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "dash" / "samples.jsonl"  # the folder is created
            base = datetime(2026, 12, 3, 10, 5, tzinfo=timezone.utc).astimezone()
            later = base.replace(minute=50)
            next_hour = base.replace(minute=0).timestamp() + 3600 + 60
            s = {"worktrees": 3, "branches": 5, "unmerged_branches": 2}
            self.assertTrue(history.record_sample(path, s, base))
            self.assertFalse(history.record_sample(path, {**s, "worktrees": 9}, later))
            self.assertTrue(history.record_sample(
                path, {**s, "branches": 7}, datetime.fromtimestamp(next_hour).astimezone()))
            self.assertEqual(len(path.read_text().splitlines()), 2)
            days = history.daily_samples(path)
            self.assertEqual(list(days.values()),
                             [{"worktrees": 3, "branches": 7, "unmerged_branches": 2}])
            self.assertEqual(history.daily_samples(Path(tmp) / "missing.jsonl"), {})

    def test_samples_reach_the_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = repo(tmp)
            path = Path(tmp) / "samples.jsonl"
            path.write_text("garbage\n" + json.dumps({
                "time": "2026-11-01T10:00:00+00:00", "worktrees": 2, "branches": 4,
                "unmerged_branches": 1}) + "\n")
            a, b = isolated(tmp, path)
            with a, b:
                day = history.compute(root)["days"][-1]
            self.assertEqual(day["sample"], {"worktrees": 2, "branches": 4, "unmerged_branches": 1})


if __name__ == "__main__":
    unittest.main()
