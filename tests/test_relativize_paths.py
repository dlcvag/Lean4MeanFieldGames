"""The path rewriter for the public release, and the packet printer's repository-relative paths."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tools" / "release"))
import mfg  # noqa: E402
import relativize_paths as rp  # noqa: E402

REPO = "/Users/gomesd/Dropbox (Personal)/Work/Lean/Lean4MFG"


class RewriteTests(unittest.TestCase):
    def test_repository_paths(self):
        text = f"see `{REPO}/lean/A.lean` and {REPO}/.claude/worktrees/x/docs/B.md and {REPO}."
        new, forms = rp.rewrite(text)
        self.assertEqual(new, "see `lean/A.lean` and docs/B.md and ..")
        self.assertEqual(forms["repository"], 3)

    def test_worktree_and_worklocal_and_other(self):
        text = ("/Users/gomesd/WorkLocal/lean4mfg/worktrees/w/tools/x.py "
                "/Users/gomesd/WorkLocal/lean4mfg/build.lock /Users/gomesd/.elan/bin")
        new, forms = rp.rewrite(text)
        self.assertEqual(new, "tools/x.py ~/WorkLocal/lean4mfg/build.lock ~/.elan/bin")
        self.assertEqual(dict(forms), {"worktree": 1, "WorkLocal": 1, "other": 1})

    def test_sibling_folder_is_not_the_repository(self):
        new, _ = rp.rewrite(f"{REPO}-drafts/x")
        self.assertEqual(new, "~/Dropbox (Personal)/Work/Lean/Lean4MFG-drafts/x")

    def test_file_url_loses_its_scheme(self):
        new, _ = rp.rewrite(f"[a](file://{REPO}/lean/A.lean) [b](file:///Users/gomesd/WorkLocal/z)")
        self.assertEqual(new, "[a](lean/A.lean) [b](~/WorkLocal/z)")

    def test_idempotent(self):
        once, _ = rp.rewrite(f"{REPO}/a /Users/gomesd/b")
        self.assertEqual(rp.rewrite(once)[0], once)

    def test_exclusions(self):
        for path in ("reviews/X.comparison.md", "refutations/a.json", "bibliography/a.bib",
                     "docs/ledger.csv", "lean-toolchain", "examples/P/lake-manifest.json",
                     "lean/AnalysisBase/A.lean", "Challenges/A/b.json", "vault/a.md"):
            self.assertIsNotNone(rp.exclusion(path), path)
        self.assertIsNone(rp.exclusion("delegated/T/TASK.md"))


class RunTests(unittest.TestCase):
    def test_check_writes_nothing_and_run_skips_binary_and_excluded(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / "reviews").mkdir()
            (root / "reviews" / "a.comparison.md").write_text(f"{REPO}/x\n")
            (root / "t.md").write_text(f"{REPO}/x\n")
            (root / "b.bin").write_bytes(b"\0" + REPO.encode())
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            result = rp.run(root, write=False)
            self.assertEqual(list(result["changed"]), ["t.md"])
            self.assertEqual((root / "t.md").read_text(), f"{REPO}/x\n")
            self.assertEqual(sum(len(v) for v in result["excluded"].values()), 1)
            rp.run(root, write=True)
            self.assertEqual((root / "t.md").read_text(), "x\n")
            self.assertEqual((root / "reviews" / "a.comparison.md").read_text(), f"{REPO}/x\n")


class ShownTests(unittest.TestCase):
    def test_packet_paths_have_no_home_folder(self):
        root = Path.home() / "somewhere" / "repo"
        self.assertEqual(mfg.shown(root / "delegated" / "T", root), "delegated/T")
        self.assertEqual(mfg.shown(root, root), ".")
        self.assertEqual(mfg.shown(Path.home() / "WorkLocal" / "lean4mfg" / "delegated" / "T", root),
                         "~/WorkLocal/lean4mfg/delegated/T")
        self.assertEqual(mfg.shown(Path("/opt/x"), root), "/opt/x")


if __name__ == "__main__":
    unittest.main()
