"""The cache of challenge checks without Lean: keys, receipts, and when a receipt is trusted.

Fakes stand for the checkers. What `check_challenge` itself decides is tested in
`test_lean_checkers.py`.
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
PASS = {"result": "pass", "detail": "PASS t", "passed": ["t"], "unproved": []}
FAIL = {"result": "fail", "detail": "FAIL t: types differ", "passed": [], "unproved": []}
PARTLY = {"result": "fail", "detail": "FAIL u: must be a theorem in both", "passed": ["t"],
          "unproved": ["u"]}


class KeyAndReceiptTests(unittest.TestCase):
    def key(self, ctx=CTX, module="C.A", config="1" * 64, challenge="2" * 64, solution="3" * 64):
        return replaycache.challenge_key(ctx, module, config, challenge, solution)

    def test_the_key_changes_with_each_of_its_inputs(self):
        base = self.key()
        self.assertRegex(base, r"^[0-9a-f]{64}$")
        self.assertEqual(base, self.key())
        changed = {self.key(module="C.B"), self.key(config="9" * 64), self.key(challenge="9" * 64),
                   self.key(solution="9" * 64), self.key(ctx=dict(CTX, checker="d" * 64)),
                   self.key(ctx=dict(CTX, toolchain="other")), self.key(ctx=dict(CTX, manifest="n" * 64))}
        self.assertEqual(len({base, *changed}), 8)
        # The two modules' keys aren't interchangeable.
        self.assertNotEqual(self.key(challenge="2" * 64, solution="3" * 64),
                            self.key(challenge="3" * 64, solution="2" * 64))

    def test_a_challenge_key_is_never_a_modules_key(self):
        self.assertNotEqual(self.key(), replaycache.module_key(CTX, "C.A", {"olean": "1" * 64}, {}, []))

    def test_only_a_clean_pass_has_an_outcome_to_cache(self):
        self.assertEqual(replaycache.cached_outcome(PASS), PASS)
        for outcome in (FAIL, None, "pass", {"result": "pass", "passed": []},
                        {"result": "pass", "passed": ["t"], "unproved": ["u"]},
                        {"result": "pass", "passed": "t"}, {"result": "pass", "passed": [1]}):
            self.assertIsNone(replaycache.cached_outcome(outcome), outcome)

    def test_a_partly_proved_challenge_has_an_outcome_to_cache(self):
        self.assertEqual(replaycache.cached_outcome(PARTLY), PARTLY)
        self.assertTrue(replaycache.is_partial(PARTLY))
        self.assertFalse(replaycache.is_partial(PASS))
        self.assertFalse(replaycache.is_partial(None))
        # None passed yet, and all are still to prove.
        self.assertIsNotNone(replaycache.cached_outcome(dict(PARTLY, passed=[], unproved=["t", "u"])))
        # A target both passed and unproved, or names that aren't names, is no outcome.
        self.assertIsNone(replaycache.cached_outcome(dict(PARTLY, passed=["u"])))
        self.assertIsNone(replaycache.cached_outcome(dict(PARTLY, unproved=[1])))
        self.assertIsNone(replaycache.cached_outcome(dict(PARTLY, result="error")))

    def test_an_outcome_must_account_for_exactly_the_challenges_targets(self):
        self.assertEqual(replaycache.cached_outcome(PARTLY, ["u", "t"]), PARTLY)
        self.assertEqual(replaycache.cached_outcome(PASS, ["t"]), PASS)
        # A third target the checker said nothing of: it failed for another reason, or stopped.
        self.assertIsNone(replaycache.cached_outcome(PARTLY, ["t", "u", "v"]))
        self.assertIsNone(replaycache.cached_outcome(PARTLY, ["t"]))
        self.assertIsNone(replaycache.cached_outcome(PASS, ["t", "u"]))

    def test_a_pass_and_a_partly_proved_outcome_never_agree(self):
        self.assertTrue(replaycache.same_verdict(PARTLY, dict(PARTLY, detail="worded otherwise")))
        self.assertFalse(replaycache.same_verdict(PARTLY, dict(PARTLY, unproved=["v"])))
        self.assertFalse(replaycache.same_verdict(PARTLY, dict(PASS, passed=["t"])))
        self.assertFalse(replaycache.same_verdict(PARTLY, None))

    def test_two_outcomes_agree_when_both_pass_the_same_targets_or_neither_passes(self):
        other = dict(PASS, passed=["t", "u"])
        self.assertTrue(replaycache.same_verdict(PASS, dict(PASS, detail="worded otherwise")))
        self.assertTrue(replaycache.same_verdict(None, None))
        self.assertFalse(replaycache.same_verdict(PASS, None))
        self.assertFalse(replaycache.same_verdict(PASS, other))

    def test_receipts_are_written_for_passes_only_and_read_back(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "challenge-receipts.jsonl"
            entries = [{"module": "C.A", "key": "a" * 64, "config": "1", "challenge": "2",
                        "solution": "3", "outcome": PASS},
                       {"module": "C.B", "key": "b" * 64, "config": "1", "challenge": "2",
                        "solution": "3", "outcome": FAIL}]
            rows = replaycache.challenge_rows(CTX, entries, by="land x", tree="abc")
            self.assertEqual([row["module"] for row in rows], ["C.A"])
            self.assertEqual((rows[0]["by"], rows[0]["tree"], rows[0]["checker"]), ("land x", "abc", "c" * 64))
            replaycache.append_receipts(path, rows)
            self.assertEqual(replaycache.read_challenge_receipts(path), {"a" * 64: PASS})

    def test_a_damaged_line_or_a_receipt_of_a_failure_is_a_miss(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "r.jsonl"
            good = {"key": "a" * 64, "outcome": PASS}
            path.write_text("\n".join([json.dumps(good), '{"key": "b', json.dumps({"key": "c" * 64, "outcome": FAIL}),
                                       json.dumps({"key": "short", "outcome": PASS}), "[]",
                                       json.dumps({"key": "d" * 64})]) + "\n", encoding="utf-8")
            self.assertEqual(replaycache.read_challenge_receipts(path), {"a" * 64: PASS})
            self.assertEqual(replaycache.read_challenge_receipts(Path(tmp) / "none"), {})

    def test_the_context_of_the_challenge_cache_is_its_own(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools" / "lean").mkdir(parents=True)
            for name in ("CheckReplay", "CheckAxioms", "CheckChallenge"):
                (root / "tools" / "lean" / f"{name}.lean").write_text(name, encoding="utf-8")
            (root / "lean-toolchain").write_text("t\n", encoding="utf-8")
            (root / "lake-manifest.json").write_text("{}", encoding="utf-8")
            kinds = {kind: replaycache.context(root, kind)["checker"] for kind in ("replay", "axioms", "challenges")}
            self.assertEqual(len(set(kinds.values())), 3)
            (root / "tools" / "lean" / "CheckChallenge.lean").write_text("changed", encoding="utf-8")
            self.assertNotEqual(replaycache.context(root, "challenges")["checker"], kinds["challenges"])
            self.assertEqual(replaycache.context(root, "replay")["checker"], kinds["replay"])


class Case(unittest.TestCase):
    """Three challenges, A, B and C, with fake keys and a fake checker, and a separate HOME."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root = self.base / "repo"
        self.root.mkdir()
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@localhost", "commit", "-q",
                        "--allow-empty", "-m", "start"], cwd=self.root, check=True)
        self.cache = self.base / "replay-cache"
        self.keys = {"A": "a" * 64, "B": "b" * 64, "C": "c" * 64}
        self.outcomes = {"A": PASS, "B": PASS, "C": FAIL}
        self.hashes = [{"A": {"olean": "1"}}]
        self.asked: list[list[str]] = []
        self.mode_of_landing = ("incremental", "")
        self.configs = {name: {"challenge_module": name, "solution_module": f"S.{name}",
                               "_path": self.root / f"{name}.json"} for name in "ABC"}
        patches = [
            mock.patch.object(mfg, "replay_cache", lambda: self.cache),
            mock.patch.object(mfg.project, "module_path", lambda root, module: self.root),
            mock.patch.object(mfg, "challenge_cache_keys", self.fake_keys),
            mock.patch.object(mfg, "run_challenge_checks", self.fake_checks),
            mock.patch.object(replaycache, "part_hashes", lambda manifest, workers=4: self.hashes[-1]),
            mock.patch.object(replaycache, "context", lambda root, kind="replay": CTX),
            mock.patch.object(mfg, "landing_replay_mode", lambda now=None: self.mode_of_landing),
            mock.patch.object(mfg, "CHALLENGE_RUNS", {}),
        ]
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)

    def fake_keys(self, root, wanted):
        entries = {name: {"module": name, "key": self.keys[name], "config": "1", "challenge": "2",
                          "solution": "3"} for name in wanted}
        return CTX, {"manifest": True}, self.hashes[0], entries

    def fake_checks(self, root, wanted):
        self.asked.append(sorted(wanted))
        return {name: dict(self.outcomes[name]) for name in wanted}

    def checks(self, mode, every=False):
        out = io.StringIO()
        with mock.patch.object(mfg, "CHALLENGE_CACHE", mode), mock.patch.object(mfg, "EVERY_CHALLENGE", every), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            found = mfg.challenge_checks(self.root, self.configs)
        return found, out.getvalue()

    def settle(self, landed=True, by="land x"):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            mfg.settle_challenge_run(self.root, by, landed)
        return out.getvalue()

    def receipts(self):
        return replaycache.read_challenge_receipts(self.cache / mfg.CHALLENGE_RECEIPTS)

    def log(self):
        path = self.cache / mfg.CHALLENGE_LOG
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()] if path.exists() else []

    def landed(self, mode="shadow"):
        """One landing that passed: its checks, and the receipts it writes."""
        self.checks(mode)
        self.settle(landed=True)


class ShadowTests(Case):
    def test_the_cache_is_on(self):
        self.assertEqual(mfg.CHALLENGE_CACHE, "on")

    def test_off_checks_everything_and_records_nothing(self):
        found, _ = self.checks("off")
        self.assertEqual((found, self.asked), (self.outcomes, [["A", "B", "C"]]))
        self.settle()
        self.assertEqual((self.receipts(), self.log()), ({}, []))

    def test_in_shadow_every_challenge_is_still_checked_whatever_the_receipts(self):
        self.landed()
        found, said = self.checks("shadow")
        self.assertEqual(self.asked, [["A", "B", "C"], ["A", "B", "C"]])
        self.assertEqual(found, self.outcomes)
        self.assertIn("3 challenges checked, 0 trusted, and receipts would cover 2", said)

    def test_a_landing_that_reached_main_writes_receipts_of_the_passes_only(self):
        self.landed()
        self.assertEqual(self.receipts(), {"a" * 64: PASS, "b" * 64: PASS})
        row, = self.log()
        self.assertEqual((row["agree"], row["receipts"], row["landed"], row["mode"]), (True, 2, True, "shadow"))

    def test_a_landing_that_was_refused_writes_none(self):
        self.checks("shadow")
        self.settle(landed=False)
        self.assertEqual(self.receipts(), {})
        self.assertEqual(self.log()[0]["receipts"], 0)

    def test_a_receipt_isnt_written_twice(self):
        self.landed()
        self.landed()
        lines = (self.cache / mfg.CHALLENGE_RECEIPTS).read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(lines), 2)

    def test_a_disagreement_in_shadow_is_recorded_and_quarantines_nothing(self):
        self.landed()
        self.outcomes["A"] = FAIL  # The same bytes, and the checker no longer passes them.
        _, said = self.checks("shadow")
        self.assertIn("1 DISAGREE with a receipt", said)
        self.settle()
        self.assertFalse((self.cache / "QUARANTINE").exists())
        last = self.log()[-1]
        self.assertFalse(last["agree"])
        self.assertIn("A: a receipt records a pass of t", last["differences"][0])
        self.assertEqual(set(self.receipts()), {"a" * 64, "b" * 64})  # Left for a person to look at.

    def test_a_file_that_changes_during_the_checks_leaves_no_receipt(self):
        self.hashes.append({"A": {"olean": "2"}})
        _, said = self.checks("shadow")
        self.assertIn("leave no receipt", said)
        self.settle()
        self.assertEqual(self.receipts(), {})

    def test_keys_that_cant_be_computed_mean_a_check_of_everything(self):
        with mock.patch.object(mfg, "challenge_cache_keys",
                               mock.Mock(side_effect=replaycache.CacheError("no manifest"))):
            found, said = self.checks("on")
        self.assertEqual((found, self.asked), (self.outcomes, [["A", "B", "C"]]))
        self.assertIn("every challenge is checked", said)
        self.assertEqual(self.settle(), "")


class OnTests(Case):
    def test_a_challenge_with_a_receipt_isnt_checked_again_and_a_failure_always_is(self):
        self.landed("on")  # Nothing has a receipt yet, so all three are checked.
        found, said = self.checks("on")
        self.assertEqual(self.asked, [["A", "B", "C"], ["C"]])
        self.assertEqual(found, self.outcomes)
        self.assertEqual(list(found), ["A", "B", "C"])
        self.assertIn("1 challenges checked, 2 trusted", said)

    def test_a_changed_key_is_a_miss(self):
        self.landed("on")
        self.keys["A"] = "d" * 64  # Its challenge, its solution or something below them changed.
        self.outcomes["A"] = FAIL
        found, _ = self.checks("on")
        self.assertEqual(self.asked[-1], ["A", "C"])
        self.assertEqual(found["A"], FAIL)

    def test_with_everything_trusted_the_checker_doesnt_run(self):
        self.outcomes["C"] = PASS
        self.landed("on")
        self.checks("on")
        self.assertEqual(self.asked, [["A", "B", "C"]])

    def test_check_outside_a_landing_and_a_due_backstop_check_everything(self):
        self.landed("on")
        self.checks("on", every=True)
        self.mode_of_landing = ("full", "the last full replay passed 50 hours ago")
        self.checks("on")
        self.assertEqual(self.asked[1:], [["A", "B", "C"], ["A", "B", "C"]])

    def test_a_full_check_that_contradicts_a_receipt_quarantines_the_caches(self):
        self.landed("on")
        self.outcomes["A"] = FAIL
        self.checks("on", every=True)
        said = self.settle(landed=False, by="full-replay")
        text = (self.cache / "QUARANTINE").read_text(encoding="utf-8")
        self.assertIn("A: a receipt records a pass of t", text)
        self.assertIn("QUARANTINE", said)
        self.assertFalse((self.cache / mfg.CHALLENGE_RECEIPTS).exists())  # Moved aside.
        self.assertEqual(len(list(self.cache.glob("challenge-receipts.quarantined-*.jsonl"))), 1)

    def test_under_a_quarantine_no_receipt_is_written(self):
        self.cache.mkdir(parents=True)
        (self.cache / "QUARANTINE").write_text("held", encoding="utf-8")
        self.checks("on")
        self.settle(landed=True)
        self.assertEqual(self.receipts(), {})

    def test_a_file_that_changes_while_receipts_are_trusted_fails_the_run(self):
        self.landed("on")
        self.hashes.append({"A": {"olean": "2"}})
        with self.assertRaises(RuntimeError):
            self.checks("on")

    def test_a_trusted_outcome_is_a_copy_so_that_a_caller_cant_change_the_next_one(self):
        self.landed("on")
        first, _ = self.checks("on")
        first["A"]["passed"].append("forged")
        second, _ = self.checks("on")
        self.assertEqual(second["A"]["passed"], ["t"])

    def test_settling_twice_or_with_no_run_does_nothing(self):
        self.assertEqual(self.settle(), "")
        self.landed("on")
        self.settle()
        self.assertEqual(len(self.log()), 1)


class AttentionTests(Case):
    def test_a_disagreement_is_something_a_person_must_see(self):
        self.landed()
        self.outcomes["A"] = FAIL
        self.checks("shadow")
        self.settle()
        rows = [row for row in mfg._jsonl(self.cache / mfg.CHALLENGE_LOG) if row.get("agree") is False]
        self.assertEqual(len(rows), 1)


if __name__ == "__main__":
    unittest.main()


class PartlyProvedTests(Case):
    """A fourth challenge, D, passes `t` and has no theorem yet for `u`."""

    def setUp(self):
        super().setUp()
        self.keys["D"] = "d" * 64
        self.outcomes["D"] = PARTLY
        self.configs["D"] = {"challenge_module": "D", "solution_module": "S.D",
                             "_path": self.root / "D.json", "theorem_names": ["t", "u"]}

    def fake_keys(self, root, wanted):
        ctx, manifest, hashes, entries = super().fake_keys(root, wanted)
        if "D" in entries:
            entries["D"]["targets"] = ["t", "u"]
        return ctx, manifest, hashes, entries

    def checks(self, mode, every=False, partial="shadow"):
        with mock.patch.object(mfg, "CHALLENGE_PARTIAL", partial):
            return super().checks(mode, every)

    def test_they_start_in_shadow(self):
        self.assertEqual(mfg.CHALLENGE_PARTIAL, "shadow")

    def test_in_shadow_its_receipt_is_written_and_it_is_still_checked(self):
        self.checks("on")
        self.settle()
        self.assertEqual(self.receipts()["d" * 64], PARTLY)
        self.assertNotIn("partial", self.log()[-1])  # It had no receipt yet.
        found, said = self.checks("on")
        self.assertEqual(self.asked[-1], ["C", "D"])  # A and B are trusted; C failed; D is shadowed.
        self.assertEqual(found["D"], PARTLY)
        self.assertIn("2 challenges checked, 2 trusted; 1 partly proved, in shadow", said)
        self.settle()
        row = self.log()[-1]
        self.assertEqual((row["agree"], row["partial"], row["partial_agree"]), (True, 1, True))

    def test_a_disagreement_in_shadow_is_recorded_and_quarantines_nothing(self):
        self.checks("on")
        self.settle()
        self.outcomes["D"] = dict(PARTLY, passed=[], unproved=["t", "u"])
        _, said = self.checks("on")
        self.assertIn("1 partly proved DISAGREE with a receipt", said)
        self.settle()
        row = self.log()[-1]
        self.assertEqual((row["agree"], row["partial_agree"]), (True, False))
        self.assertIn("D: a receipt records a pass of t with no theorem yet for u",
                      row["partial_differences"][0])
        self.assertFalse((self.cache / "QUARANTINE").exists())

    def test_switched_on_its_receipt_is_trusted(self):
        self.checks("on", partial="on")
        self.settle()
        found, said = self.checks("on", partial="on")
        self.assertEqual(self.asked[-1], ["C"])
        self.assertEqual(found["D"], PARTLY)
        self.assertIn("1 challenges checked, 3 trusted", said)

    def test_switched_on_a_check_of_everything_that_contradicts_it_is_a_disagreement(self):
        self.checks("on", partial="on")
        self.settle()
        self.outcomes["D"] = PASS  # The same bytes, and now a clean pass of one target only.
        _, said = self.checks("on", every=True, partial="on")
        self.assertIn("1 DISAGREE with a receipt", said)

    def test_off_writes_no_such_receipt_and_reads_none(self):
        self.checks("on", partial="off")
        self.settle()
        self.assertNotIn("d" * 64, self.receipts())
        self.checks("on")          # Shadow writes it.
        self.settle()
        self.assertIn("d" * 64, self.receipts())
        _, said = self.checks("on", partial="off")
        self.assertNotIn("partly proved", said)
        self.assertEqual(self.asked[-1], ["C", "D"])

    def test_a_receipt_that_doesnt_account_for_the_targets_is_a_miss(self):
        self.checks("on", partial="on")
        self.settle()
        self.configs["D"]["theorem_names"] = ["t", "u", "v"]
        with mock.patch.object(PartlyProvedTests, "fake_keys", lambda self, root, wanted: (
                CTX, {"manifest": True}, self.hashes[0],
                {n: {"module": n, "key": self.keys[n], "config": "1", "challenge": "2", "solution": "3",
                     **({"targets": ["t", "u", "v"]} if n == "D" else {})} for n in wanted})):
            mfg_patch = mock.patch.object(mfg, "challenge_cache_keys", self.fake_keys)
            mfg_patch.start(); self.addCleanup(mfg_patch.stop)
            self.checks("on", partial="on")
        self.assertEqual(self.asked[-1], ["C", "D"])
