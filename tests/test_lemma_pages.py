"""Lemma pages through `mfg.py`: starting one, and checking and recording it with the proofs.
No Lean runs here: the export's helper records are given."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))

import mfg  # noqa: E402
import proofs  # noqa: E402
from test_proofs import HELPERS, LEMMA  # noqa: E402


class LemmaPagesThroughMfg(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        patch = mock.patch.object(mfg, "export_helpers", lambda root: HELPERS)
        patch.start()
        self.addCleanup(patch.stop)

    def test_a_new_page_goes_in_its_chapter_with_the_digest(self):
        path = mfg.new_lemma_page(self.root, ["X.helper"], "Helper")
        self.assertEqual(path, self.root / "vault/_proofs/_lemmas/AnalysisBase/Lp/Helper.lemma.md")
        front, sections = proofs.parse(path.read_text(encoding="utf-8"))
        self.assertEqual((front["lemma"], front["lean"], front["lean_digest"]),
                         ("Helper", ["X.helper"], "sha256:h"))
        self.assertEqual(sorted(sections), ["Proof", "Statement"])
        with self.assertRaises(SystemExit):
            mfg.new_lemma_page(self.root, ["X.helper"], "Other")
        with self.assertRaises(SystemExit):
            mfg.new_lemma_page(self.root, ["X.nothing"])

    def test_a_page_is_refreshed_recorded_and_checked(self):
        path = self.root / "vault/_proofs/_lemmas/AnalysisBase/Lp/Helper.lemma.md"
        path.parent.mkdir(parents=True)
        path.write_text(LEMMA, encoding="utf-8")
        notes = {"U": SimpleNamespace(id="U", type="theorem", title="U", lean=["X.u"], front={})}
        ctx = proofs.lemma_context(self.root, HELPERS)
        self.assertEqual(mfg.check_lemma_pages(self.root, notes, ctx, write=False), {"Helper": [
            "its generated part is out of date: run `mfg.py proofs --write`",
            "its record is out of date: run `mfg.py proofs --write`"]})
        self.assertEqual(mfg.check_lemma_pages(self.root, notes, ctx, write=True), {"Helper": []})
        self.assertIn("X.helper : True", path.read_text(encoding="utf-8"))
        rec = json.loads(path.with_name("Helper.lemma.json").read_text(encoding="utf-8"))
        self.assertEqual((rec["lemma"], rec["theorems_used"]), ("Helper", ["U"]))
        ctx = proofs.lemma_context(self.root, HELPERS)
        self.assertEqual(mfg.check_lemma_pages(self.root, notes, ctx, write=False), {"Helper": []})

    def test_pages_against_an_old_export_say_so(self):
        path = self.root / "vault/_proofs/_lemmas/AnalysisBase/Lp/Helper.lemma.md"
        path.parent.mkdir(parents=True)
        path.write_text(LEMMA, encoding="utf-8")
        found: dict = {}
        mfg.build_written_proofs(self.root, {}, {}, {}, pdf=False, helpers={}, found_lemmas=found)
        self.assertEqual(found, {"Helper": [
            "the export has no helper records, so lemma pages can't be checked: export again"]})


if __name__ == "__main__":
    unittest.main()
