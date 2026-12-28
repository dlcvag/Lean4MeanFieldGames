"""The exporter's line format, as `mfg.read_export` reads it back. No Lean runs here."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import mfg  # noqa: E402
import project  # noqa: E402

DEF_P = "def [] (Expr.const `Prop []) := (Expr.const `True [])"
DEF_Q = "def [] (Expr.const `Prop []) := (Expr.const `False [])"


def record(statement: str, *closure: str) -> dict:
    return {"kind": "theorem", "range": None, "module": "AnalysisBase.T", "signature": "s",
            "level_params": [], "statement": statement, "statement_deps": list(closure),
            "local_closure": [{"name": n, "kind": "def", "internal": False} for n in closure],
            "boundary": ["Or"], "upstream": [], "proof_uses": []}


def lines(*fields: list) -> str:
    return "".join(json.dumps(f, separators=(",", ":")) + "\n" for f in fields)


EXPORT = lines(
    ["data", "Review.P", DEF_P],
    ["data", "Review.Q", DEF_Q],
    ["requested", "Review.a", record("[] A", "Review.P", "Review.Q")],
    ["requested", "Review.b", record("[] B", "Review.Q")],
    ["project", {"name": "Review.P", "kind": "def", "module": "AnalysisBase.T"}],
    ["end"],
)


class Restamp(unittest.TestCase):
    """`migrate-fingerprints`, one record at a time."""

    def test_a_record_valid_under_the_old_form_gets_the_new_value(self):
        entry = {"kind": "agent", "fingerprint": "old", "by": "x"}
        self.assertEqual(mfg.restamp(entry, "old", "new"), "restamped")
        self.assertEqual(entry, {"kind": "agent", "fingerprint": "new", "by": "x"})

    def test_a_record_that_was_out_of_date_stays_so(self):
        entry = {"kind": "human", "fingerprint": "earlier"}
        self.assertEqual(mfg.restamp(entry, "old", "new"), "stale")
        self.assertEqual(entry["fingerprint"], "earlier")

    def test_running_it_again_changes_nothing(self):
        entry = {"kind": "agent", "fingerprint": "new"}
        self.assertEqual(mfg.restamp(entry, "old", "new"), "current")
        self.assertEqual(entry["fingerprint"], "new")

    def test_a_note_with_no_statement_now_is_left_alone(self):
        entry = {"kind": "agent", "fingerprint": "old"}
        self.assertEqual(mfg.restamp(entry, "old", None), "stale")
        self.assertEqual(entry["fingerprint"], "old")


class PropConstant(unittest.TestCase):
    def test_the_exporters_flag_is_used_when_present(self):
        import coherence
        self.assertTrue(coherence.is_prop_constant({"prop": True, "data": "def [] sha256:aa := sha256:bb"}))
        self.assertFalse(coherence.is_prop_constant({"prop": False, "data": DEF_P}))

    def test_the_older_text_form_is_still_recognized(self):
        import coherence
        text = "def [] Lean.Expr.sort (Lean.Level.zero) := Lean.Expr.const `True []"
        self.assertTrue(coherence.is_prop_constant({"data": text}))
        self.assertFalse(coherence.is_prop_constant({"data": "def [] sha256:aa := sha256:bb"}))


class ReadExport(unittest.TestCase):
    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def test_closure_data_is_put_back_and_shared(self):
        data = mfg.read_export(self.write("p.json", EXPORT))
        a, b = data["requested"]["Review.a"], data["requested"]["Review.b"]
        self.assertEqual([[x["name"], x["data"]] for x in a["local_closure"]],
                         [["Review.P", DEF_P], ["Review.Q", DEF_Q]])
        self.assertIs(a["local_closure"][1]["data"], b["local_closure"][0]["data"])
        self.assertEqual(data["project"], [{"name": "Review.P", "kind": "def", "module": "AnalysisBase.T"}])

    def test_helper_records_are_kept_apart_from_the_requested(self):
        helper = {"kind": "theorem", "module": "AnalysisBase.T", "signature": "h : True",
                  "helper_uses": [], "proof_helpers": [], "proof_reaches": [],
                  "proof_upstream": [], "proof_digest": "sha256:h"}
        text = EXPORT.replace('["end"]', json.dumps(["helper", "Review.h", helper]) + '\n["end"]')
        data = mfg.read_export(self.write("p.json", text))
        self.assertEqual(data["helpers"], {"Review.h": helper})
        self.assertEqual(sorted(data["requested"]), ["Review.a", "Review.b"])
        self.assertEqual(mfg.read_export(self.write("q.json", EXPORT))["helpers"], {})

    def test_fingerprint_is_that_of_the_whole_format(self):
        # Approvals record fingerprints, so the new format must give exactly the old ones.
        new = mfg.read_export(self.write("p.json", EXPORT))
        old = json.loads(json.dumps(new))  # As the exporter printed it whole, with the data inline.
        self.assertIn("data", old["requested"]["Review.a"]["local_closure"][0])
        old_path = self.write("old.json", json.dumps(old))
        note = project.Note("A", Path("A.md"), "AnalysisBase", "Lp", {"lean": ["Review.a"]})
        self.assertEqual(
            project.fingerprint(note, [new["requested"]["Review.a"]], {"mathlib": "x"}),
            project.fingerprint(note, [mfg.read_export(old_path)["requested"]["Review.a"]],
                                {"mathlib": "x"}))

    def test_strings_are_shared_across_files(self):
        strings: dict[str, str] = {}
        one = mfg.read_export(self.write("p.json", EXPORT), strings)
        two = mfg.read_export(self.write("c.json", EXPORT), strings)
        self.assertIs(one["requested"]["Review.a"]["local_closure"][0]["data"],
                      two["requested"]["Review.a"]["local_closure"][0]["data"])

    def test_an_export_cut_short_is_refused(self):
        path = self.write("p.json", EXPORT.rsplit('["end"]', 1)[0])
        self.assertFalse(mfg.export_complete(path))
        with self.assertRaisesRegex(RuntimeError, "incomplete"):
            mfg.read_export(path)
        self.assertTrue(mfg.export_complete(self.write("q.json", EXPORT)))

    def test_lake_build_lines_are_skipped(self):
        path = self.write("p.json", "✔ [2/3] Built lean4mfg_export\n" + EXPORT)
        self.assertEqual(set(mfg.read_export(path)["requested"]), {"Review.a", "Review.b"})
        self.assertTrue(mfg.export_complete(path))


class EmptyExport(unittest.TestCase):
    """An export with no record is a failed export: it must never pass as current."""

    def setUp(self):
        self.root = Path(tempfile.mkdtemp())
        self.dir = mfg.state_dir(self.root)

    def write(self, production: str, challenges: str) -> None:
        (self.dir / "production.json").write_text(production, encoding="utf-8")
        (self.dir / "challenges.json").write_text(challenges, encoding="utf-8")

    def test_end_line_alone_is_empty(self):
        self.write(lines(["end"]), EXPORT)
        self.assertEqual(mfg.empty_exports(self.root), ["production.json"])

    def test_missing_and_blank_files_are_empty(self):
        (self.dir / "challenges.json").write_text("", encoding="utf-8")
        self.assertEqual(mfg.empty_exports(self.root), ["production.json", "challenges.json"])

    def test_old_format_without_records_is_empty(self):
        self.write('{"requested": {}, "project": []}', EXPORT)
        self.assertEqual(mfg.empty_exports(self.root), ["production.json"])

    def test_real_exports_are_not_empty(self):
        self.write(EXPORT, EXPORT)
        self.assertEqual(mfg.empty_exports(self.root), [])

    def test_finish_export_refuses_an_empty_export(self):
        self.write(lines(["end"]), lines(["end"]))
        digest = "d"
        original = project.input_hash
        project.input_hash = lambda root: digest
        try:
            with self.assertRaises(RuntimeError):
                mfg.finish_export(self.root, {"export:checks": {}}, digest)
        finally:
            project.input_hash = original
        self.assertFalse((self.dir / "inputs.sha").exists())


if __name__ == "__main__":
    unittest.main()
