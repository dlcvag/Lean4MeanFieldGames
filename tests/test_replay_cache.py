"""The replay cache without Lean: the key, the receipts file, and who may write a receipt.

A fake checker stands for `check_replay`. The tests that compile Lean and run the real checker
are in `test_lean_checkers.py`.
"""
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import mfg  # noqa: E402
import replaycache  # noqa: E402

CTX = {"checker": "c" * 64, "toolchain": "leanprover/lean4:v4.35.0", "manifest": "m" * 64}


def manifest(**imports):
    """A manifest of modules named by keyword, each with the project modules it imports."""
    return {name: {"module": name, "parts": [f"/x/{name}.olean"], "project": list(needs),
                   "external": ["Mathlib"]} for name, needs in imports.items()}


def hashes(**parts):
    return {name: {"olean": digest * 64} for name, digest in parts.items()}


class KeyTests(unittest.TestCase):
    def key(self, ctx=CTX, module="A", parts=None, imports=None, external=("Mathlib",)):
        return replaycache.module_key(ctx, module, parts or {"olean": "1" * 64}, imports or {},
                                      list(external))

    def test_the_key_changes_with_each_of_its_inputs(self):
        base = self.key()
        self.assertRegex(base, r"^[0-9a-f]{64}$")
        self.assertEqual(base, self.key())
        changed = {
            "module": self.key(module="B"),
            "bytes": self.key(parts={"olean": "2" * 64}),
            "a new part": self.key(parts={"olean": "1" * 64, "olean.private": "1" * 64}),
            "an import": self.key(imports={"B": "k" * 64}),
            "external imports": self.key(external=("Mathlib", "Batteries")),
            "toolchain": self.key(ctx=dict(CTX, toolchain="leanprover/lean4:v4.36.0")),
            "manifest": self.key(ctx=dict(CTX, manifest="n" * 64)),
            "checker": self.key(ctx=dict(CTX, checker="d" * 64)),
        }
        self.assertEqual(len({base, *changed.values()}), len(changed) + 1, changed)
        with mock.patch.object(replaycache, "VERSION", "replay-2"):
            self.assertNotEqual(base, self.key())

    def test_the_key_doesnt_depend_on_the_order_of_imports_or_parts(self):
        one = self.key(parts={"olean": "1" * 64, "olean.server": "2" * 64},
                       imports={"B": "k" * 64, "C": "l" * 64}, external=("X", "Y"))
        two = self.key(parts={"olean.server": "2" * 64, "olean": "1" * 64},
                       imports={"C": "l" * 64, "B": "k" * 64}, external=("Y", "X"))
        self.assertEqual(one, two)

    def test_a_change_below_a_module_changes_its_key(self):
        graph = manifest(A=[], B=["A"], C=["B"], D=[])
        before = replaycache.keys(CTX, graph, hashes(A="1", B="2", C="3", D="4"))
        after = replaycache.keys(CTX, graph, hashes(A="9", B="2", C="3", D="4"))
        self.assertEqual([m for m in graph if before[m] != after[m]], ["A", "B", "C"])
        self.assertLess(list(before).index("A"), list(before).index("B"))
        self.assertLess(list(before).index("B"), list(before).index("C"))

    def test_the_context_reads_the_checker_the_toolchain_and_the_manifest(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "tools/lean").mkdir(parents=True)
            files = {"tools/lean/CheckReplay.lean": "a", "lean-toolchain": "t\n", "lake-manifest.json": "{}"}
            for name, text in files.items():
                (root / name).write_text(text, encoding="utf-8")
            base = replaycache.context(root)
            self.assertEqual(base["toolchain"], "t")
            for name in files:
                (root / name).write_text(files[name] + "x", encoding="utf-8")
                self.assertNotEqual(replaycache.context(root), base, name)
                (root / name).write_text(files[name], encoding="utf-8")
            self.assertEqual(replaycache.context(root), base)

    def test_keys_refuse_an_import_that_isnt_listed_and_a_cycle(self):
        with self.assertRaisesRegex(replaycache.CacheError, "isn't being replayed"):
            replaycache.keys(CTX, manifest(B=["A"]), hashes(B="2"))
        with self.assertRaisesRegex(replaycache.CacheError, "import each other"):
            replaycache.keys(CTX, manifest(A=["B"], B=["A"]), hashes(A="1", B="2"))

    def test_a_long_chain_of_imports_needs_no_deep_recursion(self):
        names = [f"M{i}" for i in range(5000)]
        graph = {name: {"module": name, "parts": ["/x.olean"], "project": names[i + 1:i + 2],
                        "external": []} for i, name in enumerate(names)}
        found = replaycache.keys(CTX, graph, {name: {"olean": "1" * 64} for name in names})
        self.assertEqual(len(set(found.values())), 5000)

    def test_the_part_is_named_by_its_suffix_and_hashes_read_the_bytes(self):
        self.assertEqual(replaycache.part_name("/a/b/X.Y.olean"), "olean")
        self.assertEqual(replaycache.part_name("/a/b/Y.olean.private"), "olean.private")
        with self.assertRaises(replaycache.CacheError):
            replaycache.part_name("/a/b/Y.lean")
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "A.olean"
            path.write_bytes(b"one")
            graph = {"A": {"module": "A", "parts": [str(path)], "project": [], "external": []}}
            first = replaycache.part_hashes(graph)
            stat = path.stat()
            path.write_bytes(b"two")  # The same size, and the same time below: still another hash.
            import os
            os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
            self.assertNotEqual(replaycache.part_hashes(graph), first)

    def test_the_manifest_must_cover_exactly_the_modules_asked_for(self):
        line = json.dumps({"module": "A", "parts": ["/x/A.olean"], "project": [], "external": ["M"]})
        self.assertEqual(list(replaycache.parse_manifest(line + "\n", ["A"])), ["A"])
        for text, modules in ((line, ["A", "B"]), (line + "\n" + line, ["A"]), ("{oops", ["A"]),
                              (line, []), (json.dumps({"module": "A"}), ["A"]),
                              (json.dumps({"module": "A", "parts": [], "project": [], "external": []}), ["A"])):
            with self.assertRaises(replaycache.CacheError, msg=text):
                replaycache.parse_manifest(text, modules)


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(__import__("shutil").rmtree, self.dir)
        self.path = self.dir / "cache" / "receipts.jsonl"

    def test_a_missing_file_has_no_receipts(self):
        self.assertEqual(replaycache.read_receipts(self.path), set())

    def test_only_whole_lines_with_a_well_formed_key_count(self):
        good, cut = "a" * 64, "b" * 64
        self.path.parent.mkdir()
        self.path.write_text("\n".join([
            json.dumps({"key": good, "module": "A"}),
            "not json at all",
            json.dumps([good.replace("a", "c")]),
            json.dumps({"key": "short"}),
            json.dumps({"key": "G" * 64}),
            json.dumps({"key": 7}),
            json.dumps({"module": "no key"}),
            json.dumps({"key": cut, "module": "B"})[:-9],  # Cut short, with its key whole.
        ]), encoding="utf-8")
        self.assertEqual(replaycache.read_receipts(self.path), {good})

    def test_bytes_that_arent_text_spoil_only_their_line(self):
        self.path.parent.mkdir()
        self.path.write_bytes(b'\xff\xfe{"key": "' + b"d" * 64 + b'"}\n{"key": "' + b"e" * 64 + b'"}\n')
        self.assertEqual(replaycache.read_receipts(self.path), {"e" * 64})

    def test_appending_after_a_cut_line_loses_only_that_line(self):
        self.path.parent.mkdir()
        self.path.write_text(json.dumps({"key": "a" * 64}) + "\n" + '{"key": "' + "b" * 64, encoding="utf-8")
        replaycache.append_receipts(self.path, [{"key": "c" * 64}, {"key": "d" * 64}])
        self.assertEqual(replaycache.read_receipts(self.path), {"a" * 64, "c" * 64, "d" * 64})
        replaycache.append_receipts(self.path, [])
        self.assertEqual(len(self.path.read_text(encoding="utf-8").splitlines()), 4)

    def test_a_module_is_trusted_only_with_everything_below_it(self):
        graph = manifest(A=[], B=["A"], C=["B"], D=[])
        found = replaycache.keys(CTX, graph, hashes(A="1", B="2", C="3", D="4"))
        self.assertEqual(replaycache.trusted(graph, found, set()), set())
        self.assertEqual(replaycache.trusted(graph, found, set(found.values())), set(graph))
        # A receipt for C alone, as a forged line might give, trusts nothing: B and A have none.
        self.assertEqual(replaycache.trusted(graph, found, {found["C"], found["D"]}), {"D"})
        self.assertEqual(replaycache.trusted(graph, found, {found["A"], found["C"]}), {"A"})

    def test_a_receipt_says_where_it_came_from(self):
        graph = manifest(A=[], B=["A"])
        parts = hashes(A="1", B="2")
        found = replaycache.keys(CTX, graph, parts)
        rows = replaycache.receipt_rows(CTX, graph, parts, found, ["B"], {"B": 3}, "land x", "abc")
        self.assertEqual(len(rows), 1)
        row = rows[0]
        self.assertEqual((row["key"], row["module"], row["declarations"], row["by"], row["tree"]),
                         (found["B"], "B", 3, "land x", "abc"))
        self.assertEqual(row["imports"], {"A": found["A"]})
        self.assertEqual({row[k] for k in CTX}, set(CTX.values()))
        replaycache.append_receipts(self.path, rows)
        self.assertEqual(replaycache.read_receipts(self.path), {found["B"]})


class FakeChecker:
    """Stands for `check_replay`: lists the files of a folder as modules, and passes or fails."""

    def __init__(self, folder: Path, imports: dict[str, list[str]]):
        self.folder, self.imports, self.verdict, self.calls, self.during = folder, imports, 0, [], None
        for name in imports:
            (folder / f"{name}.olean").write_bytes(name.encode())

    def __call__(self, root, name, *args, stdout=None):
        self.calls.append(args)
        if args[0] == "--manifest":
            lines = [json.dumps({"module": m, "parts": [str(self.folder / f"{m}.olean")],
                                 "project": self.imports[m], "external": ["Mathlib"]}) for m in args[1:]]
            return subprocess.CompletedProcess(args, 0, "\n".join(lines) + "\n", "")
        assert args[0] == "--timings" and args[2] == "--trusted", args
        trusted = Path(args[3]).read_text(encoding="utf-8").split()
        replayed = list(args[4:])
        Path(args[1]).write_text(json.dumps({"declarations": 2 * len(replayed), "modules": [
            {"module": m, "declarations": 2} for m in replayed]}), encoding="utf-8")
        if self.during:
            self.during()
        if self.verdict:
            return subprocess.CompletedProcess(args, 1, "", "check_replay: FAIL, the kernel rejects")
        return subprocess.CompletedProcess(args, 0, f"check_replay: OK ({len(replayed)} modules, "
                                                    f"{len(trusted)} modules trusted)\n", "")


class WriterTests(unittest.TestCase):
    """Section 4 of the proposal: a receipt is written only by a landing that passed every gate."""

    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(__import__("shutil").rmtree, self.dir)
        self.root = self.dir / "trial"
        (self.root / "tools/lean").mkdir(parents=True)
        (self.root / ".lake/build/bin").mkdir(parents=True)
        (self.root / ".lake/build/bin/check_replay").write_text("", encoding="utf-8")
        for name in ("tools/lean/CheckReplay.lean", "tools/lean/CheckAxioms.lean", "lean-toolchain",
                     "lake-manifest.json"):
            (self.root / name).write_text(name, encoding="utf-8")
        (self.dir / "oleans").mkdir()
        self.checker = FakeChecker(self.dir / "oleans", {"A": [], "B": ["A"], "C": []})
        self.modules = ["A", "B", "C"]
        self.receipts = self.dir / "work" / "replay-cache" / "receipts.jsonl"
        for name, value in (("lean_exe", self.checker), ("work_root", lambda: self.dir / "work"),
                            ("replayed_modules", lambda root: list(self.modules))):
            patch = mock.patch.object(mfg, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.out, self.err = io.StringIO(), io.StringIO()

    def quiet(self, function, *args):
        with contextlib.redirect_stdout(self.out), contextlib.redirect_stderr(self.err):
            return function(*args)

    def shadow_log(self):
        path = self.receipts.with_name("shadow.jsonl")
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]

    def test_a_check_in_incremental_mode_passes_and_writes_nothing(self):
        self.assertEqual(self.quiet(mfg.replay_problems, self.root, self.modules, "incremental"), [])
        self.assertFalse(self.receipts.exists())
        self.assertEqual(list(self.checker.calls[-1][4:]), self.modules)  # A cold cache replays all.
        with self.assertRaises(ValueError):
            mfg.replay_problems(self.root, self.modules, "cached")

    def test_the_shadow_run_of_a_landing_writes_receipts_and_the_next_one_replays_nothing(self):
        with mfg.phase_timing("a landing") as timer:
            self.quiet(mfg.shadow_replay, self.root, "work/T")
        rows = [json.loads(line) for line in self.receipts.read_text(encoding="utf-8").splitlines()]
        self.assertEqual([row["module"] for row in rows], self.modules)
        self.assertEqual({row["by"] for row in rows}, {"land work/T"})
        self.assertEqual(rows[0]["declarations"], 2)
        self.assertIn("replay, incremental (shadow)", [name for name, _ in timer.rows])
        self.assertIn("passed", timer.notes[0])
        self.assertIn("3 modules replayed, 0 trusted", timer.notes[0])
        self.quiet(mfg.shadow_replay, self.root, "work/U")
        self.assertEqual(list(self.checker.calls[-1][4:]), [])
        self.assertEqual(len(self.receipts.read_text(encoding="utf-8").splitlines()), 3)
        log = self.shadow_log()
        self.assertEqual([(row["replayed"], row["trusted"], row["receipts"]) for row in log],
                         [(3, 0, 3), (0, 3, 0)])
        # A module that changed is replayed with what imports it, and nothing else.
        (self.dir / "oleans" / "A.olean").write_bytes(b"changed")
        self.quiet(mfg.shadow_replay, self.root, "work/V")
        self.assertEqual(list(self.checker.calls[-1][4:]), ["A", "B"])
        self.assertEqual(Path(self.checker.calls[-1][3]).read_text(encoding="utf-8").split(), ["C"])

    def test_a_failed_incremental_replay_writes_nothing_and_is_said_loudly(self):
        self.checker.verdict = 1
        with mfg.phase_timing("a landing") as timer:
            self.quiet(mfg.shadow_replay, self.root, "work/T")  # It returns: the landing stands.
        self.assertFalse(self.receipts.exists())
        self.assertIn("DISAGREEMENT", self.err.getvalue())
        self.assertTrue(any("DISAGREEMENT" in note for note in timer.notes))
        self.assertEqual(self.shadow_log()[0]["incremental"], "failed")
        found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertEqual(found.rows(by="land x", tree=""), [])

    def test_a_file_that_changes_during_the_run_fails_it_and_writes_nothing(self):
        path = self.dir / "oleans" / "C.olean"
        self.checker.during = lambda: path.write_bytes(path.read_bytes() + b"+")
        found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertIn("changed during the run", found.problems[0])
        self.assertEqual(found.rows(by="land x", tree=""), [])
        self.quiet(mfg.shadow_replay, self.root, "work/T")
        self.assertFalse(self.receipts.exists())

    def test_a_checker_that_changes_during_the_run_fails_it(self):
        self.checker.during = lambda: (self.root / "tools/lean/CheckReplay.lean").write_text("new", encoding="utf-8")
        found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertIn("changed during the run", found.problems[0])

    def test_a_changed_checker_or_pin_forgets_every_receipt(self):
        self.quiet(mfg.shadow_replay, self.root, "work/T")
        for name in ("tools/lean/CheckReplay.lean", "lean-toolchain", "lake-manifest.json"):
            before = (self.root / name).read_text(encoding="utf-8")
            (self.root / name).write_text(before + " changed", encoding="utf-8")
            found = self.quiet(mfg.incremental_replay, self.root, self.modules)
            self.assertEqual((found.replayed, found.trusted), (self.modules, 0), name)
            (self.root / name).write_text(before, encoding="utf-8")
        found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertEqual((found.replayed, found.trusted), ([], 3))

    def test_a_shadow_run_that_cant_run_never_raises_and_writes_nothing(self):
        def broken(root, name, *args, stdout=None):
            raise RuntimeError("no checker today")
        with mock.patch.object(mfg, "lean_exe", broken), mfg.phase_timing("a landing") as timer:
            self.quiet(mfg.shadow_replay, self.root, "work/T")
        self.assertFalse(self.receipts.exists())
        self.assertIn("couldn't finish", timer.notes[0])
        listing_fails = lambda root, name, *args, stdout=None: subprocess.CompletedProcess(args, 1, "", "boom")
        with mock.patch.object(mfg, "lean_exe", listing_fails):
            found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertIn("couldn't run", found.problems[0])
        self.assertIn("boom", found.problems[0])

    def test_no_shadow_run_where_no_checker_was_built(self):
        (self.root / ".lake/build/bin/check_replay").unlink()
        self.quiet(mfg.shadow_replay, self.root, "work/T")
        self.assertEqual(self.checker.calls, [])
        self.assertFalse(self.receipts.parent.exists())

    def test_a_damaged_receipts_file_is_a_miss(self):
        self.quiet(mfg.shadow_replay, self.root, "work/T")
        text = self.receipts.read_text(encoding="utf-8")
        self.receipts.write_text(text[:len(text) // 2], encoding="utf-8")  # Cut in the second line.
        found = self.quiet(mfg.incremental_replay, self.root, self.modules)
        self.assertEqual(found.replayed, ["B", "C"])



class TwoModeChecker(FakeChecker):
    """Also stands for a full replay, and rejects the modules named in `bad` whenever it is asked
    to replay them, as the kernel would. A trusted module is never looked at."""

    def __init__(self, folder, imports):
        super().__init__(folder, imports)
        self.bad: set[str] = set()
        self.bad_axioms: set[str] = set()  # Modules with a declaration on a forbidden axiom.
        self.axiom_calls: list[tuple] = []

    def __call__(self, root, name, *args, stdout=None):
        if name == "check_axioms":
            # As the real checker: it judges the modules it is given and everything they import.
            self.axiom_calls.append(args)
            reached, stack = set(), list(args)
            while stack:
                module = stack.pop()
                if module not in reached:
                    reached.add(module)
                    stack += self.imports.get(module, [])
            if self.bad_axioms & reached:
                return subprocess.CompletedProcess(args, 1, "", "check_axioms: FAIL (1 problems)\n  X depends on sorryAx")
            return subprocess.CompletedProcess(args, 0, f"check_axioms: OK ({len(reached)} declarations)\n", "")
        if args[0] == "--manifest":
            return super().__call__(root, name, *args)
        self.calls.append(args)
        replayed = list(args[4:]) if len(args) > 2 and args[2] == "--trusted" else list(args[2:])
        Path(args[1]).write_text(json.dumps({"declarations": 2 * len(replayed), "seconds": {},
                                             "modules": [{"module": m, "declarations": 2}
                                                         for m in replayed]}), encoding="utf-8")
        if self.bad & set(replayed):
            return subprocess.CompletedProcess(args, 1, "", "check_replay: FAIL, the kernel rejects")
        return subprocess.CompletedProcess(args, 0, f"check_replay: OK ({len(replayed)} modules)\n", "")


class SwitchTests(unittest.TestCase):
    """The replay cache switched on (4 December 2026): a landing replays what has no receipt, and
    the backstop of full replays, with its quarantine, arrives in the same change."""

    setUp = WriterTests.setUp
    quiet = WriterTests.quiet

    def setUp(self):  # noqa: F811
        WriterTests.setUp(self)
        (self.dir / "oleans2").mkdir()
        self.checker = TwoModeChecker(self.dir / "oleans2", {"A": [], "B": ["A"], "C": []})
        for name, value in (("lean_exe", self.checker),
                            ("production_modules", lambda root: list(self.modules))):
            patch = mock.patch.object(mfg, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.cache = self.dir / "work" / "replay-cache"

    def rows(self, name):
        path = self.cache / name
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()] \
            if path.exists() else []

    def full_passed(self, hours_ago=0.0):
        from datetime import datetime, timedelta, timezone
        at = (datetime.now(timezone.utc) - timedelta(hours=hours_ago)).strftime("%Y-%m-%dT%H:%M:%SZ")
        mfg._log_row(self.cache / "full.jsonl", {"at": at, "passed": True, "tree": "t"})

    def land(self, label="proof/x", landed=True):
        """A landing's replay, as `land_gated` runs it: the gate, then what it leaves behind."""
        with mfg.landing_replay(label) as plan:
            problems = self.quiet(mfg.gate_replay, self.root, self.modules)
        self.quiet(mfg.finish_landing_replay, self.root, plan, landed and not problems)
        return problems, plan

    # Which replay a landing runs.

    def test_with_no_full_replay_on_record_a_landing_replays_everything(self):
        self.assertEqual(mfg.landing_replay_mode()[0], "full")
        self.assertIn("no full replay is on record", mfg.landing_replay_mode()[1])

    def test_after_a_full_replay_a_landing_is_incremental_until_it_is_old(self):
        self.full_passed(hours_ago=1)
        self.assertEqual(mfg.landing_replay_mode(), ("incremental", ""))
        (self.cache / "full.jsonl").unlink()
        self.full_passed(hours_ago=mfg.FULL_REPLAY_HOURS + 1)
        mode, why = mfg.landing_replay_mode()
        self.assertEqual(mode, "full")
        self.assertIn("hours ago", why)

    def test_a_failed_full_replay_is_not_the_backstop(self):
        mfg._log_row(self.cache / "full.jsonl", {"at": mfg._stamp(), "passed": False})
        self.assertEqual(mfg.landing_replay_mode()[0], "full")

    def test_thirty_landings_on_receipts_force_a_full_replay(self):
        self.full_passed(hours_ago=1)
        for n in range(mfg.FULL_REPLAY_LANDINGS):
            self.assertEqual(mfg.landing_replay_mode()[0], "incremental", n)
            self.assertEqual(self.land(f"proof/{n}")[0], [])
        mode, why = mfg.landing_replay_mode()
        self.assertEqual(mode, "full")
        self.assertIn("30 landings have relied on receipts", why)

    def test_outside_a_landing_the_gate_always_replays_everything(self):
        self.full_passed()
        self.assertEqual(self.quiet(mfg.gate_replay, self.root, self.modules), [])
        self.assertEqual(self.checker.calls[-1][0], "--timings")
        self.assertNotIn("--trusted", self.checker.calls[-1])
        self.assertEqual(self.rows("receipts.jsonl"), [])

    # What a landing writes.

    def test_an_incremental_landing_writes_receipts_only_once_it_is_on_main(self):
        self.full_passed()
        problems, plan = self.land(landed=False)  # Refused by some other gate.
        self.assertEqual((problems, plan["mode"]), ([], "incremental"))
        self.assertEqual(self.rows("receipts.jsonl"), [])
        self.assertEqual(self.rows("landings.jsonl"), [])
        self.land("proof/y")
        self.assertEqual([row["module"] for row in self.rows("receipts.jsonl")], self.modules)
        self.assertEqual({row["by"] for row in self.rows("receipts.jsonl")}, {"land proof/y"})
        self.assertEqual(self.rows("landings.jsonl")[0]["landing"], "proof/y")
        self.land("proof/z")  # Everything is trusted now.
        self.assertEqual(list(self.checker.calls[-1][4:]), [])

    def test_a_module_the_kernel_rejects_fails_an_incremental_landing_and_writes_nothing(self):
        self.full_passed()
        self.land("proof/good")
        (self.dir / "oleans2" / "B.olean").write_bytes(b"tampered")  # No receipt for these bytes.
        self.checker.bad = {"B"}
        problems, _ = self.land("proof/bad")
        self.assertIn("incremental kernel replay failed", problems[0])
        self.assertEqual(len(self.rows("landings.jsonl")), 1)
        self.assertFalse((self.cache / "QUARANTINE").exists())

    def test_a_full_landing_records_the_backstop_and_the_receipts(self):
        problems, plan = self.land()
        self.assertEqual((problems, plan["mode"]), ([], "full"))
        self.assertTrue(self.rows("full.jsonl")[-1]["passed"])
        self.assertEqual(self.rows("full.jsonl")[-1]["by"], "land proof/x")
        self.assertEqual(len(self.rows("receipts.jsonl")), 3)
        self.assertEqual(mfg.landing_replay_mode(), ("incremental", ""))

    def test_a_full_landing_that_is_refused_records_nothing(self):
        self.land(landed=False)
        self.assertEqual(self.rows("full.jsonl"), [])
        self.assertEqual(self.rows("receipts.jsonl"), [])

    # The residual risk, recorded as a test: a wrong receipt, and what catches it.

    def forge(self):
        """A receipt for a module the kernel rejects, as something other than a landing could write."""
        self.full_passed()
        self.land("proof/honest")
        self.checker.bad = {"B"}  # The receipts still vouch for B's bytes.

    def test_a_forged_receipt_passes_an_incremental_landing(self):
        self.forge()
        self.assertEqual(self.land("proof/later")[0], [])  # This is what the backstop is for.

    def test_the_full_replay_catches_it_and_quarantines_the_cache(self):
        self.forge()
        self.land("proof/later")
        (self.cache / "full.jsonl").unlink()  # The backstop is due.
        problems, plan = self.land("proof/caught")
        self.assertIn("kernel replay failed", problems[0])
        self.assertIn("disagreement", plan)
        marker = (self.cache / "QUARANTINE").read_text(encoding="utf-8")
        self.assertIn("a receipt is wrong", marker)
        self.assertIn("proof/later", marker)
        self.assertFalse((self.cache / "receipts.jsonl").exists())
        self.assertEqual(len(list(self.cache.glob("receipts.quarantined-*.jsonl"))), 1)
        mode, why = mfg.landing_replay_mode()
        self.assertEqual(mode, "full")
        self.assertIn("quarantined", why)
        self.full_passed()  # Even a later passing full replay doesn't lift it: a person does.
        self.assertEqual(mfg.landing_replay_mode()[0], "full")
        (self.cache / "QUARANTINE").unlink()
        self.assertEqual(mfg.landing_replay_mode()[0], "incremental")

    def test_a_full_replay_that_fails_new_work_is_no_quarantine(self):
        self.checker.bad = {"C"}  # No receipt vouches for it: the landing's own fault.
        problems, plan = self.land("proof/new")
        self.assertTrue(problems)
        self.assertNotIn("disagreement", plan)
        self.assertFalse((self.cache / "QUARANTINE").exists())

    # The environment check's cache, switched on the same day, under the same backstop.

    def axioms(self):
        return self.quiet(mfg.gate_axioms, self.root, self.modules, self.modules)

    def land_axioms(self, label="proof/x", landed=True):
        with mfg.landing_replay(label) as plan:
            replay = self.quiet(mfg.gate_replay, self.root, self.modules)
            result = self.axioms()
        self.quiet(mfg.finish_landing_replay, self.root, plan,
                   landed and not replay and result.returncode == 0)
        return result, plan

    def test_outside_a_landing_every_module_is_checked_and_nothing_is_written(self):
        self.full_passed()
        result = self.axioms()
        self.assertEqual(result.returncode, 0)
        self.assertEqual(list(self.checker.axiom_calls[-1]), self.modules)
        self.assertEqual(self.rows(mfg.AXIOM_RECEIPTS), [])

    def test_a_landing_checks_what_has_no_receipt_and_then_nothing(self):
        self.full_passed()
        result, plan = self.land_axioms()
        self.assertEqual((result.returncode, plan["axioms_mode"]), (0, "incremental"))
        self.assertEqual(list(self.checker.axiom_calls[-1]), self.modules)  # A cold cache.
        self.assertEqual([row["module"] for row in self.rows(mfg.AXIOM_RECEIPTS)], self.modules)
        calls = len(self.checker.axiom_calls)
        result, _ = self.land_axioms("proof/y")
        self.assertEqual(result.returncode, 0)
        self.assertEqual(len(self.checker.axiom_calls), calls)  # The checker wasn't even run.
        self.assertIn("no module is new", result.stdout)

    def test_a_changed_module_is_checked_again_with_what_imports_it(self):
        self.full_passed()
        self.land_axioms()
        (self.dir / "oleans2" / "A.olean").write_bytes(b"changed")
        self.land_axioms("proof/y")
        self.assertEqual(list(self.checker.axiom_calls[-1]), ["A", "B"])

    def test_a_refused_landing_writes_no_receipt_of_the_environment_check(self):
        self.full_passed()
        self.land_axioms(landed=False)
        self.assertEqual(self.rows(mfg.AXIOM_RECEIPTS), [])

    def test_a_new_module_on_a_forbidden_axiom_fails_an_incremental_landing(self):
        self.full_passed()
        self.land_axioms()
        (self.dir / "oleans2" / "C.olean").write_bytes(b"now with sorry")
        self.checker.bad_axioms = {"C"}
        result, _ = self.land_axioms("proof/bad")
        self.assertEqual(result.returncode, 1)
        self.assertIn("sorryAx", result.stderr)
        self.assertEqual(len(self.rows(mfg.AXIOM_RECEIPTS)), 3)  # Nothing new was written.

    def test_the_two_caches_never_share_a_receipt(self):
        self.full_passed()
        self.land("proof/replay-only")  # Receipts of the replay alone.
        self.assertEqual(len(self.rows("receipts.jsonl")), 3)
        result, _ = self.land_axioms("proof/y")
        self.assertEqual(list(self.checker.axiom_calls[-1]), self.modules)  # Still all to check.
        replay = {row["key"] for row in self.rows("receipts.jsonl")}
        axioms = {row["key"] for row in self.rows(mfg.AXIOM_RECEIPTS)}
        self.assertFalse(replay & axioms)

    def test_a_changed_axiom_checker_forgets_its_receipts_and_not_the_replays(self):
        (self.root / "tools/lean/CheckAxioms.lean").write_text("v1", encoding="utf-8")
        self.full_passed()
        self.land_axioms()
        (self.root / "tools/lean/CheckAxioms.lean").write_text("v2", encoding="utf-8")
        self.land_axioms("proof/y")
        self.assertEqual(list(self.checker.axiom_calls[-1]), self.modules)
        self.assertEqual(list(self.checker.calls[-1][4:]), [])  # The replay still trusts its own.

    def test_a_forged_axiom_receipt_is_caught_by_the_full_check_and_quarantines_both(self):
        self.full_passed()
        self.land_axioms("proof/honest")
        self.checker.bad_axioms = {"B"}  # The receipts still vouch for B's bytes.
        result, _ = self.land_axioms("proof/later")
        self.assertEqual(result.returncode, 0)  # This is what the backstop is for.
        (self.cache / "full.jsonl").unlink()  # The backstop is due.
        result, plan = self.land_axioms("proof/caught")
        self.assertEqual((result.returncode, plan["axioms_mode"]), (1, "full"))
        self.assertIn("disagreement", plan)
        self.assertIn("a receipt is wrong", (self.cache / "QUARANTINE").read_text(encoding="utf-8"))
        self.assertFalse((self.cache / mfg.AXIOM_RECEIPTS).exists())
        self.assertFalse((self.cache / "receipts.jsonl").exists())
        self.assertEqual(len(list(self.cache.glob("*.quarantined-*.jsonl"))), 2)

    def test_a_full_landing_writes_the_environment_checks_receipts_too(self):
        result, plan = self.land_axioms()  # No full replay on record: the backstop runs.
        self.assertEqual((result.returncode, plan["axioms_mode"]), (0, "full"))
        self.assertEqual(len(self.rows(mfg.AXIOM_RECEIPTS)), 3)

    def test_the_full_replay_command_fails_on_the_environment_check_and_records_no_pass(self):
        self.checker.bad_axioms = {"A"}
        self.assertEqual(self.run_full(), 1)
        self.assertFalse(self.rows("full.jsonl")[-1]["passed"])
        self.assertFalse((self.cache / "QUARANTINE").exists())  # Nothing vouched for it.
        self.assertEqual(mfg.landing_replay_mode()[0], "full")

    # The command and the nightly job.

    def run_full(self):
        with mock.patch.object(mfg, "build", lambda root: None):
            return self.quiet(mfg.full_replay, self.root)

    def test_the_full_replay_command_records_a_pass_and_writes_receipts(self):
        self.assertEqual(self.run_full(), 0)
        row = self.rows("full.jsonl")[-1]
        self.assertEqual((row["passed"], row["by"], row["modules"]), (True, "full-replay", 3))
        self.assertEqual(len(self.rows("receipts.jsonl")), 3)

    def test_the_full_replay_command_quarantines_on_a_wrong_receipt(self):
        self.forge()
        self.assertEqual(self.run_full(), 1)
        self.assertFalse(self.rows("full.jsonl")[-1]["passed"])
        self.assertTrue((self.cache / "QUARANTINE").exists())

    def test_the_full_replay_command_fails_plainly_when_nothing_vouched_for_the_module(self):
        self.checker.bad = {"A"}
        self.assertEqual(self.run_full(), 1)
        self.assertFalse((self.cache / "QUARANTINE").exists())

    def test_a_full_replay_of_main_is_queued_when_the_last_is_a_day_old_and_only_once(self):
        qdir = self.dir / "queue"
        with mock.patch.dict(os.environ, {mfg.workqueue.DIR_VARIABLE: str(qdir)}), \
                mock.patch.object(mfg, "main_checkout", lambda root: self.root):
            self.quiet(mfg.queue_nightly_replay, self.root)
            self.quiet(mfg.queue_nightly_replay, self.root)
            jobs = mfg.workqueue.read_state(qdir)["jobs"]
            self.assertEqual([job["kind"] for job in jobs], ["full-replay"])
            self.assertIn("ignoring the replay cache", mfg.workqueue.describe_args(jobs[0]))
        with mock.patch.dict(os.environ, {mfg.workqueue.DIR_VARIABLE: str(self.dir / "queue2")}):
            self.full_passed(hours_ago=2)
            self.quiet(mfg.queue_nightly_replay, self.root)
            self.assertEqual(mfg.workqueue.read_state(self.dir / "queue2")["jobs"], [])

    def test_the_schedulers_command_for_the_job(self):
        job = {"kind": "full-replay", "args": {}, "folder": str(self.root)}
        machine = mock.Mock(mfg_argv=lambda folder: ["python3", "mfg.py"])
        self.assertEqual(mfg.workqueue.command_of(job, "full-replay", machine),
                         ["python3", "mfg.py", "full-replay"])

if __name__ == "__main__":
    unittest.main()
