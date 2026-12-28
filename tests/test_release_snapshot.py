"""Tests for tools/release/snapshot.py, using a temporary git repository."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools" / "release"))
import snapshot  # noqa: E402

# In two parts, so that a clean-up of home paths in tracked files leaves these fixtures alone.
HOME = "/Users/" + "gomesd"


def git(repo, *a):
    subprocess.run(["git", "-C", str(repo), *a], check=True, capture_output=True)


class SnapshotTest(unittest.TestCase):
    def setUp(self):
        self._t = tempfile.TemporaryDirectory()
        self.addCleanup(self._t.cleanup)
        base = Path(self._t.name).resolve()
        self.repo = base / "repo"
        self.out = base / "out"
        self.repo.mkdir()
        git(self.repo, "init", "-q")
        git(self.repo, "config", "user.email", "t@example.com")
        git(self.repo, "config", "user.name", "T")
        self.patterns = base / "private-patterns.txt"
        self.patterns.write_text("# test\nremove: paper_registry/ExampleDraft2099.toml\n"
                                 "text: ExampleDraft2099\n"
                                 r"path: (?:\.\./)+Sibling-private/[\w.-]+(?:/Papers/\w+)?"
                                 "\n")
        files = {
            "README.md": "hello\n",
            "lean/A.lean": "-- path /Users/alice/Work/x\n",
            "docs/drafts/x.md": "draft\n",
            "pending_decisions.md": "private\n",
            "delegated/T/TASK.md": "task\n",
            "comms/m/0001.md": "msg mail bob@university.edu\n",
            "reviews/R.json": "{}\n",
            "docs/proposals/PLAN.md": "internal plan\n",
            "reviews/S.comparison.md": "The source is "
                                       "`../../../Sibling-private/p-one/Papers/p_one/A.lean:12`"
                                       " and `../LICENSE`.\n",
            "docs/history/antigravity_comments.md": "comments\n",
            "docs/history/codex_comments.md": "comments\n",
            "docs/history/KEPT.md": "a record that ships\n",
            "docs/audits/2026-12-15-author-questions.md": "questions\n",
            "docs/audits/2026-12-15.md": "an audit that ships\n",
            "reviews/N.comparison.md": f"Ran {HOME}/WorkLocal/lean4mfg/x and "
                                       f"{HOME}/Dropbox (Personal)/Work/Lean/Lean4MFG/tools/mfg.py\n",
            "tools/release/relativize_paths.py": f"HOME = '{HOME}'\n",
            "CONTRIBUTING.md": "contact diogo.gomes@kaust.edu.sa\n",
            "paper_registry/ExampleDraft2099.toml": "x\n",
            "docs/notes.md": "see ExampleDraft2099 and noreply@anthropic.com\n",
            "bibliography/mfgv10_nn.bib": "@a{k,\n  abstract = {x},\n  local-url = {y},\n}\n",
        }
        for n, c in files.items():
            p = self.repo / n
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(c)
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "init")
        (self.repo / "untracked.txt").write_text("secret\n")
        (self.repo / "README.md").write_text("modified\n")

    def run_snap(self, out=None, commit="HEAD", patterns=None):
        return snapshot.main(["--out", str(out or self.out), "--commit", commit,
                              "--private-patterns", str(patterns or self.patterns)],
                             repo=self.repo)

    def test_export_and_report(self):
        self.run_snap()
        tree = self.out / "tree"
        self.assertEqual((tree / "README.md").read_text(), "hello\n")  # from commit
        self.assertFalse((tree / "untracked.txt").exists())
        self.assertFalse((tree / "docs/drafts/x.md").exists())
        self.assertFalse((tree / "pending_decisions.md").exists())
        self.assertFalse((tree / "paper_registry/ExampleDraft2099.toml").exists())
        for kept in ("delegated/T/TASK.md", "comms/m/0001.md", "reviews/R.json"):
            self.assertTrue((tree / kept).exists(), kept)
        report = (self.out / "SNAPSHOT_REPORT.md").read_text()
        self.assertIn("docs/drafts/x.md", report)
        self.assertIn("/Users/alice", report)
        self.assertIn("bob@university.edu", report)
        self.assertNotIn("noreply@anthropic.com`", report)
        self.assertIn("private pattern", report.lower())
        self.assertIn("`docs/notes.md`: 1 line(s)", report)
        self.assertNotIn("ExampleDraft2099 and", report)
        self.assertIn("is not in the exported commit", report)  # no bibliography script
        self.assertIn("`abstract`", report)

    def test_missing_private_patterns_file(self):
        self.run_snap(patterns=self.out.parent / "nope.txt")
        report = (self.out / "SNAPSHOT_REPORT.md").read_text()
        self.assertIn("Private patterns file not found", report)
        self.assertTrue((self.out / "tree/pending_decisions.md").exists() is False)

    def test_repo_unchanged(self):
        before = subprocess.run(["git", "-C", str(self.repo), "status", "--porcelain"],
                                capture_output=True, text=True).stdout
        self.run_snap()
        after = subprocess.run(["git", "-C", str(self.repo), "status", "--porcelain"],
                               capture_output=True, text=True).stdout
        self.assertEqual(before, after)

    def test_refuses_output_inside_repo(self):
        with self.assertRaises(SystemExit):
            self.run_snap(self.repo / "snap")
        with self.assertRaises(SystemExit):
            self.run_snap(self.repo.parent)  # contains the repository
        self.assertFalse((self.repo / "snap").exists())

    def test_refuses_nonempty_output(self):
        self.out.mkdir()
        (self.out / "f").write_text("x")
        with self.assertRaises(SystemExit):
            self.run_snap()

    def test_unknown_commit(self):
        with self.assertRaises(SystemExit):
            self.run_snap(commit="nonexistent")


    def test_owner_decisions_of_9_december(self):
        self.run_snap()
        tree = self.out / "tree"
        self.assertEqual(sorted(p.name for p in (tree / "docs" / "proposals").iterdir()),
                         ["README.md"])
        self.assertTrue((tree / "CONTRIBUTING.md").exists())
        report = (self.out / "SNAPSHOT_REPORT.md").read_text()
        self.assertIn("docs/proposals/PLAN.md", report)
        self.assertNotIn("diogo.gomes@kaust.edu.sa", report)


    def test_owner_decisions_of_24_december(self):
        self.run_snap()
        tree = self.out / "tree"
        self.assertEqual(sorted(p.name for p in (tree / "docs" / "history").iterdir()),
                         ["KEPT.md"])
        self.assertEqual(sorted(p.name for p in (tree / "docs" / "audits").iterdir()),
                         ["2026-12-15.md"])
        report = (self.out / "SNAPSHOT_REPORT.md").read_text()
        self.assertIn("docs/history/codex_comments.md", report)
        self.assertIn("docs/audits/2026-12-15-author-questions.md", report)

    def test_private_paths_replaced_with_a_manifest(self):
        import json
        self.run_snap()
        tree = self.out / "tree"
        text = (tree / "reviews" / "S.comparison.md").read_text()
        self.assertEqual(text, "The source is `<private source>/A.lean:12` and `../LICENSE`.\n")
        manifest = json.loads((tree / "reviews" / "REWRITTEN_PATHS.json").read_text())
        self.assertIn("reviews/S.comparison.md", manifest)
        report = (self.out / "SNAPSHOT_REPORT.md").read_text()
        self.assertIn("1 private path(s) replaced", report)
        self.assertNotIn("Sibling-private", report)

    def test_no_path_patterns_changes_nothing_else(self):
        other = self.patterns.parent / "none.txt"
        other.write_text("# no patterns\n")
        self.run_snap(patterns=other)
        text = (self.out / "tree" / "reviews" / "S.comparison.md").read_text()
        self.assertIn("../../../Sibling-private/p-one", text)

    def test_home_paths_rewritten_with_a_manifest(self):
        import hashlib
        import json
        self.run_snap()
        tree = self.out / "tree"
        text = (tree / "reviews" / "N.comparison.md").read_text()
        self.assertEqual(text, "Ran ~/WorkLocal/lean4mfg/x and tools/mfg.py\n")
        manifest = json.loads((tree / "reviews" / "REWRITTEN_PATHS.json").read_text())
        original = (self.repo / "reviews" / "N.comparison.md").read_bytes()
        self.assertEqual(manifest["reviews/N.comparison.md"], {
            "original_sha256": hashlib.sha256(original).hexdigest(),
            "published_sha256": hashlib.sha256(text.encode()).hexdigest()})
        # The code that names the patterns is left as it is.
        self.assertIn(HOME, (tree / "tools/release/relativize_paths.py").read_text())

    def test_proposals_readme_replaces_the_removed_folder(self):
        self.run_snap()
        readme = self.out / "tree" / "docs" / "proposals" / "README.md"
        self.assertIn("not published", readme.read_text())
        self.assertFalse((self.out / "tree" / "docs" / "proposals" / "PLAN.md").exists())

if __name__ == "__main__":
    unittest.main()
