"""Challenges of one paper that declare the same names: the rounds they are loaded in, and the
joined export. No Lean runs here."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import mfg  # noqa: E402

DEF_A = "def [] (Expr.const `Prop []) := (Expr.const `True [])"
DEF_B = "def [] (Expr.const `Prop []) := (Expr.const `False [])"


def lines(*fields: list) -> bytes:
    return "".join(json.dumps(f, separators=(",", ":")) + "\n" for f in fields).encode()


def record(module: str, statement: str, *closure: str) -> dict:
    return {"kind": "theorem", "range": None, "module": module, "signature": "s",
            "level_params": [], "statement": statement, "statement_deps": list(closure),
            "local_closure": [{"name": n, "kind": "def", "internal": False} for n in closure],
            "boundary": [], "upstream": [], "proof_uses": []}


MAIN = "Challenges.Papers.P2026.MainTheorems"
SUPP = "Challenges.Papers.P2026.Supplementary"


class Rounds(unittest.TestCase):
    def test_one_challenge_per_paper_is_one_round(self):
        modules = ["Challenges", "Challenges.AnalysisBase.Lp", "Challenges.Papers.A.MainTheorems",
                   "Challenges.Papers.B.MainTheorems"]
        self.assertEqual(mfg.challenge_rounds(modules), [sorted(modules)])

    def test_a_paper_with_two_challenges_splits(self):
        modules = ["Challenges", MAIN, SUPP, "Challenges.Papers.B.MainTheorems",
                   "Challenges.AnalysisBase.Lp"]
        rounds = mfg.challenge_rounds(modules)
        self.assertEqual(rounds, [["Challenges", "Challenges.AnalysisBase.Lp",
                                   "Challenges.Papers.B.MainTheorems", MAIN], [SUPP]])
        self.assertEqual(sorted(m for r in rounds for m in r), sorted(modules))

    def test_three_challenges_three_rounds(self):
        third = "Challenges.Papers.P2026.Z"
        self.assertEqual(mfg.challenge_rounds([third, SUPP, MAIN]), [[MAIN], [SUPP], [third]])

    def test_empty(self):
        self.assertEqual(mfg.challenge_rounds([]), [])


class Join(unittest.TestCase):
    def test_joined_export_reads_back(self):
        first = lines(
            ["data", "P.D", DEF_A],
            ["requested", "P.D", record(MAIN, "[] D")],
            ["requested", "P.main", record(MAIN, "[] M", "P.D")],
            ["helper", "P.h", {"module": MAIN}],
            ["project", {"name": "P.D", "kind": "def", "module": MAIN}],
            ["end"])
        second = b"lake: building\n" + lines(
            ["data", "P.D", DEF_B],
            ["requested", "P.D", record(SUPP, "[] D")],
            ["requested", "P.supp", record(SUPP, "[] S", "P.D")],
            ["helper", "P.h", {"module": SUPP}],
            ["project", {"name": "P.D", "kind": "def", "module": SUPP}],
            ["end"])
        with tempfile.TemporaryDirectory() as d:
            parts = [Path(d) / "a", Path(d) / "b"]
            parts[0].write_bytes(first)
            parts[1].write_bytes(second)
            target = Path(d) / "challenges.json"
            mfg.join_export_parts(parts, target)
            self.assertTrue(mfg.export_complete(target))
            self.assertEqual(target.read_bytes().count(b'["end"]'), 1)
            data = mfg.read_export(target)
        self.assertEqual(set(data["requested"]), {"P.D", "P.main", "P.supp"})
        self.assertEqual(data["requested"]["P.D"]["module"], MAIN)
        # Each target's closure is read with its own round's data.
        self.assertEqual(data["requested"]["P.main"]["local_closure"][0]["data"], DEF_A)
        self.assertEqual(data["requested"]["P.supp"]["local_closure"][0]["data"], DEF_B)
        self.assertEqual(data["helpers"]["P.h"]["module"], MAIN)
        self.assertEqual([p["module"] for p in data["project"]], [MAIN, SUPP])


class Exporter(unittest.TestCase):
    def fake_exe(self, calls):
        def run(root, exe, *args, stdout=None):
            mods = list(args[1:])
            calls.append(mods)
            out = [["data", "P.D", DEF_A]]
            out += [["requested", f"{m}.t", record(m, "[] T", "P.D")] for m in mods]
            stdout.write(lines(*out, ["end"]))
            return SimpleNamespace(returncode=0, stderr="")
        return run

    def test_rounds_run_separately_and_join(self):
        calls: list = []
        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(mfg, "state_dir", lambda root: Path(d)), \
                mock.patch.object(mfg, "lean_exe", self.fake_exe(calls)):
            mods = ["Challenges", MAIN, SUPP]
            mfg.exporter(Path(d), ["x"], mods, "challenges", rounds=mfg.challenge_rounds(mods))
            self.assertEqual(calls, [["Challenges", MAIN], [SUPP]])
            data = mfg.read_export(Path(d) / "challenges.json")
            self.assertEqual(set(data["requested"]),
                             {"Challenges.t", f"{MAIN}.t", f"{SUPP}.t"})
            self.assertEqual(sorted(p.name for p in Path(d).iterdir()),
                             ["challenges.json", "challenges.names"])

    def test_one_round_is_one_run(self):
        calls: list = []
        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(mfg, "state_dir", lambda root: Path(d)), \
                mock.patch.object(mfg, "lean_exe", self.fake_exe(calls)):
            mfg.exporter(Path(d), ["x"], ["Challenges", MAIN], "challenges",
                         rounds=mfg.challenge_rounds(["Challenges", MAIN]))
            self.assertEqual(calls, [["Challenges", MAIN]])

    def test_a_failed_round_leaves_nothing(self):
        def failing(root, exe, *args, stdout=None):
            if SUPP in args:
                return SimpleNamespace(returncode=1, stderr="clash")
            stdout.write(lines(["end"]))
            return SimpleNamespace(returncode=0, stderr="")
        with tempfile.TemporaryDirectory() as d, \
                mock.patch.object(mfg, "state_dir", lambda root: Path(d)), \
                mock.patch.object(mfg, "lean_exe", failing):
            with self.assertRaises(RuntimeError):
                mfg.exporter(Path(d), ["x"], [MAIN, SUPP], "challenges",
                             rounds=mfg.challenge_rounds([MAIN, SUPP]))
            self.assertEqual([p.name for p in Path(d).iterdir()], ["challenges.names"])


class Checks(unittest.TestCase):
    def test_each_round_is_one_checker_run(self):
        calls: list = []

        def run(root, exe, *args):
            paths = list(args[1:])
            calls.append(paths)
            out = "".join(json.dumps({"config": p, "code": 0, "out": "PASS x", "err": ""}) + "\n"
                          for p in paths)
            return SimpleNamespace(returncode=0, stdout=out, stderr="")
        wanted = {SUPP: {"_path": Path("/s.json")}, MAIN: {"_path": Path("/m.json")},
                  "Challenges.Papers.B.MainTheorems": {"_path": Path("/b.json")}}
        with mock.patch.object(mfg, "lean_exe", run):
            checks = mfg.run_challenge_checks(Path("/"), wanted)
        self.assertEqual(calls, [["/b.json", "/m.json"], ["/s.json"]])
        self.assertEqual(list(checks), list(wanted))
        self.assertTrue(all(c["result"] == "pass" for c in checks.values()))


if __name__ == "__main__":
    unittest.main()
