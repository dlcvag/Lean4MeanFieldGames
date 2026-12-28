"""Tests for the dashboard's growth history (`tools/dashboard/history.py`). No Lean, no network."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools" / "dashboard"))
import history  # noqa: E402

LEDGER = """id,type,check_result,formal_evidence,label,review,in_book_of_results
A,theorem,pass,proof checked,Proved,approved,yes
B,theorem,,stated,Queued,pending,no
C,definition,,defined,,stale,yes
"""


def git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True,
                   env={"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
                        "GIT_COMMITTER_EMAIL": "t@t", "PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin",
                        "GIT_AUTHOR_DATE": "2026-11-01T10:00:00+00:00",
                        "GIT_COMMITTER_DATE": "2026-11-01T10:00:00+00:00"})


class Buckets(unittest.TestCase):
    def test_paths(self):
        self.assertEqual(history.bucket("lean/AnalysisBase/Lp/X.lean"), "AnalysisBase")
        self.assertEqual(history.bucket("lean/Papers/Foo/X.lean"), "Papers")
        self.assertEqual(history.bucket("examples/Foo/lean/Papers/Foo/X.lean"), "Papers")
        self.assertEqual(history.bucket("examples/Foo/Challenges/Papers/Foo/X.lean"), "Challenges")
        self.assertEqual(history.bucket("Challenges/AnalysisBase/X.lean"), "Challenges")
        self.assertIsNone(history.bucket("lean/AnalysisBase/X.md"))
        self.assertIsNone(history.bucket("vendor/lean/AnalysisBase/X.lean"))
        self.assertIsNone(history.bucket("examples/Foo/.lake/packages/x/Y.lean"))


class Ledger(unittest.TestCase):
    def test_figures(self):
        f = history.ledger_figures(LEDGER)
        self.assertEqual((f["notes"], f["theorems"], f["proved"], f["definitions"], f["in_book"]), (3, 2, 1, 1, 2))
        self.assertEqual((f["approved"], f["pending"], f["stale"]), (1, 1, 1))
        self.assertEqual((f["theorems_in_book"], f["proved_in_book"], f["definitions_in_book"]), (1, 1, 1))

    def test_empty(self):
        self.assertEqual(history.ledger_figures("")["notes"], 0)


class Commits(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(history.kind_of("chore(land): merge x"), "landings")
        self.assertEqual(history.kind_of("chore(reviews): codex audits y"), "audits")
        self.assertEqual(history.kind_of("feat(lp): z"), "features")
        self.assertEqual(history.kind_of("fix(book): z"), "fixes")
        self.assertEqual(history.kind_of("docs: z"), "other")


class Compute(unittest.TestCase):
    def test_small_repository(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, cache = Path(tmp) / "repo", Path(tmp) / "cache"
            root.mkdir()
            git(root, "init", "-q", "-b", "main")
            (root / "lean" / "AnalysisBase").mkdir(parents=True)
            (root / "lean" / "AnalysisBase" / "A.lean").write_text("a\nb\nc\n")
            (root / "docs").mkdir()
            (root / "docs" / "ledger.csv").write_text(LEDGER)
            (root / "tasks").mkdir()
            (root / "vault" / "_proofs" / "AnalysisBase" / "Lp").mkdir(parents=True)
            (root / "vault" / "_proofs" / "AnalysisBase" / "Lp" / "A.proof.md").write_text("x\n")
            (root / "vault" / "_proofs" / "AnalysisBase" / "Lp" / "A.proof.json").write_text("{}\n")
            # A proof record isn't a written proof, and prose with no `.proof.json` is one.
            (root / "vault" / "_proofs" / "AnalysisBase" / "Lp" / "B.proof.md").write_text(
                '---\nnote: "B"\n---\n\n<!-- generated:start -->\nx\n<!-- generated:end -->\n')
            (root / "vault" / "_proofs" / "AnalysisBase" / "Lp" / "C.proof.md").write_text(
                '---\nnote: "C"\n---\n\n## Proof\n\nBy hand.\n')
            (root / "tasks" / "T.toml").write_text('id = "T"\nstatus = "open"\n')
            git(root, "add", "-A")
            git(root, "commit", "-q", "-m", "feat(x): first")
            with mock.patch.object(history, "CACHE", cache):
                h = history.compute(root)
                again = history.compute(root)  # from the cache
            day = h["days"][-1]
            self.assertEqual(day["lean"]["AnalysisBase"], 3)
            self.assertEqual(day["lean_files"], 1)
            self.assertEqual(day["ledger"]["proved"], 1)
            self.assertEqual(day["tasks"], {"open": 1})
            self.assertEqual(day["written_proofs"], 2)
            self.assertEqual(day["commits"], {"features": 1})
            self.assertEqual(again["days"][-1]["lean"], day["lean"])
            csv_text = history.to_csv(h)
            self.assertIn("lean_lines_total", csv_text.splitlines()[0])
            self.assertTrue(csv_text.splitlines()[1].startswith("2026-11-01,"))


if __name__ == "__main__":
    unittest.main()
