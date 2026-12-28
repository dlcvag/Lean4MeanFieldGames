"""Tests of landing, delegation records, dispatch and the watch, on temporary Git repositories.

HOME points into the temporary folder, so clones, logs and any budget are never the real ones. The
compiled Lean is faked as in test_coherence, and the gates are faked, since test_coherence and
test_lean_checkers test them. No test starts Codex: they use --dry-run or a fake executable.
"""
import contextlib
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import coherence  # noqa: E402
import mfg  # noqa: E402
import project  # noqa: E402
from test_coherence import CHALLENGE, COMPARISON, THEOREM, Fixture, note_text  # noqa: E402

TASK = """id = "{id}"
stage = "{stage}"
status = "{status}"
attempts = {attempts}
claim_id = ""
owner_system = ""
owner_worker = ""
claimed_at = ""
note = "{note}"
challenge = "{challenge}"
"""
SOLUTION = "lean/AnalysisBase/Lp/T.lean"
REPORT = "delegated/T/REPORT.md"


def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True, check=True).stdout.strip()


class Repository(Fixture):
    """Fixture's small project, committed on main, with one packet and a separate HOME."""

    assigned_to = "codex"

    def setUp(self):
        super().setUp()
        self.home = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.home)
        patch = mock.patch.dict(os.environ, HOME=str(self.home))
        patch.start()
        self.addCleanup(patch.stop)
        (self.home / ".gitconfig").write_text("[user]\n\tname = tester\n\temail = t@example.com\n", encoding="utf-8")
        self.gate = 0
        self.gate_calls = []
        self.write_task("T", note="Tails", challenge=CHALLENGE)
        (self.root / "delegated/T").mkdir(parents=True)
        self.write_packet()
        (self.root / ".gitignore").write_text(".lake/\nbook/_build/\nbook/AnalysisBase/**/*.tex\n", encoding="utf-8")
        (self.root / "docs").mkdir()
        self.write_ledger(self.root)
        for path in ("vault/PDEBase", "vault/MFG", "vault/Papers", "book/AnalysisBase", "book/PDEBase",
                     "book/MFG", "book/Papers"):
            (self.root / path / ".gitkeep").write_text("", encoding="utf-8")
        git(self.root, "init", "-q", "-b", "main")
        self.commit("start")
        for name, fake in (("compute", self.fake_compute), ("check", self.fake_check),
                           ("link_store", lambda root: 0), ("build_book", lambda root, args: 0),
                           ("refresh", self.fake_refresh)):
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)

    def write_task(self, name, stage="review", status="open", attempts=0, note="", challenge=""):
        (self.root / "tasks" / f"{name}.toml").write_text(
            TASK.format(id=name, stage=stage, status=status, attempts=attempts, note=note, challenge=challenge),
            encoding="utf-8")

    def write_packet(self, tasks=("T",), allowed=(SOLUTION, REPORT)):
        (self.root / "delegated/T/packet.toml").write_text(
            f'id = "T"\nassigned_to = "{self.assigned_to}"\ntasks = {json.dumps(list(tasks))}\n'
            f"allowed_paths = {json.dumps(list(allowed))}\n", encoding="utf-8")

    def not_for_landing(self):
        path = self.root / "delegated/T/packet.toml"
        path.write_text(path.read_text(encoding="utf-8") + "land = false\n", encoding="utf-8")
        self.commit("not for landing")

    def commit(self, message, root=None):
        root = root or self.root
        git(root, "add", "-A")
        git(root, "commit", "-q", "-m", message)

    def state(self, root):
        """What the compiled Lean would say of this tree: proved once the solution file exists."""
        production = json.loads(json.dumps(self.production))
        checks = {}
        if (root / SOLUTION).exists():
            checks = {CHALLENGE: {"result": "pass", "detail": ""}}
            production["requested"][THEOREM] = {
                **json.loads(json.dumps(self.challenges["requested"][THEOREM])), "module": "AnalysisBase.Lp.T"}
        return production, checks

    def fake_compute(self, root):
        production, checks = self.state(root)
        records, problems, notes, deps = coherence.build(root, production, self.challenges, checks)
        return records, problems, notes, deps, {**self.challenges["requested"], **production["requested"]}

    def write_ledger(self, root):
        records = self.fake_compute(root)[0]
        (root / "docs/ledger.csv").write_text(coherence.ledger_text(records), encoding="utf-8")

    def fake_check(self, root, base, pdf=True):
        self.gate_calls.append((root, base, pdf))
        if self.gate == 0:
            self.write_ledger(root)
        return self.gate

    def fake_refresh(self, root, pdf=True):
        self.write_ledger(root)
        return 0

    def main_head(self):
        return git(self.root, "rev-parse", "HEAD")

    def approve_on_main(self, note, *kinds):
        self.approve(note, *kinds)
        self.commit(f"approve {note}")

    def audit_tails(self):
        self.approve_on_main("Good", "agent", "human")
        record = self.fake_compute(self.root)[0]["Tails"]
        project.save_review(self.root, "Tails", {"kind": "agent", "fingerprint": record["fingerprint"]})
        self.commit("audit")

    def worker_commits(self, *paths, branch="work/T"):
        """Delegated work, in the clone `delegate` made, or an ordinary branch here."""
        if branch == "work/T":
            clone = mfg.delegated_workspace("T")
            if not clone.exists():
                self.quiet(mfg.delegate, self.root, "T")
        else:
            clone = self.root
            git(clone, "switch", "-q", "-c", branch)
        for path in paths:
            target = clone / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("proof\n", encoding="utf-8")
        self.commit("work", clone)
        if clone == self.root:
            git(clone, "switch", "-q", "main")

    def quiet(self, function, *args, **kwargs):
        self.out, self.err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(self.out), contextlib.redirect_stderr(self.err):
            return function(*args, **kwargs)

    def refused(self, *args, text="", function=None):
        before = self.main_head()
        outcome = self.quiet(function or mfg.land, self.root, *args)
        # A refusal, plain or one that passes by itself, which the queue tries again.
        self.assertIn(outcome, (1, mfg.TRANSIENT), self.out.getvalue() + self.err.getvalue())
        self.assertIn(text, self.err.getvalue())
        self.assertEqual(self.main_head(), before, "main moved on a refusal")
        return outcome

    def fake_codex(self):
        """A stand-in on PATH, so a real launch can never happen, that records its arguments."""
        folder = self.home / "bin"
        folder.mkdir(exist_ok=True)
        path = folder / "codex"
        path.write_text(f'#!/bin/sh\nprintf "%s\\n" "$@" > "{self.home}/codex-args"\n', encoding="utf-8")
        path.chmod(path.stat().st_mode | stat.S_IEXEC)
        patch = mock.patch.object(mfg, "tool_path", lambda: f"{folder}{os.pathsep}/usr/bin{os.pathsep}/bin")
        patch.start()
        self.addCleanup(patch.stop)

    def codex_started(self):
        return (self.home / "codex-args").exists()

    def task(self, name="T"):
        return project.load_tasks(self.root)[name]


class LandRefusalTests(Repository):
    def test_unaudited_note_is_refused(self):
        self.approve_on_main("Good", "agent", "human")
        self.worker_commits(SOLUTION)
        self.refused("T", None, text="Tails still needs: agent")
        self.assertEqual(self.gate_calls, [])

    def test_a_statement_for_a_proof_already_on_main_lands_for_audit(self):
        self.approve_on_main("Good", "agent", "human")
        (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (self.root / SOLUTION).write_text("proof\n", encoding="utf-8")
        self.commit("a proof-first proof, on main before its statement is audited")
        self.worker_commits(REPORT)
        # As when the note is new with this work: main's ledger doesn't yet have it as proved.
        ledger = self.root / "docs/ledger.csv"
        ledger.write_text(ledger.read_text(encoding="utf-8").replace("proof checked", "stated"),
                          encoding="utf-8")
        self.commit("the ledger before the statement")
        outcome = self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertIn("proof-first exception", self.out.getvalue())
        self.assertEqual(self.fake_compute(self.root)[0]["Tails"]["valid_reviews"], [])
        self.assertFalse(self.fake_compute(self.root)[0]["Tails"]["in_book"])

    def test_the_exception_never_covers_work_that_changes_the_proof(self):
        self.approve_on_main("Good", "agent", "human")
        (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (self.root / SOLUTION).write_text("proof\n", encoding="utf-8")
        self.commit("a proof on main")
        self.quiet(mfg.delegate, self.root, "T")
        target = mfg.delegated_workspace("T") / SOLUTION
        target.write_text("another proof\n", encoding="utf-8")
        self.commit("change the proof", mfg.delegated_workspace("T"))
        self.refused("T", None, text="Tails still needs: agent")

    def test_stale_fingerprint_is_refused(self):
        self.audit_tails()
        self.worker_commits(SOLUTION)
        self.write_note("Tails", note_text("theorem", [THEOREM], "Every one is [[Good]].",
                                           challenge=CHALLENGE, task="T"))
        self.commit("reword after the audit")
        self.refused("T", None, text="changed after its review")

    def test_definition_without_a_persons_approval_is_refused(self):
        self.approve_on_main("Good", "agent")
        record = self.fake_compute(self.root)[0]["Tails"]
        project.save_review(self.root, "Tails", {"kind": "agent", "fingerprint": record["fingerprint"]})
        self.commit("audit")
        self.worker_commits(SOLUTION)
        self.refused("T", None, text="depends on Good, which isn't approved")

    def test_mfg_statement_without_its_whole_panel_is_refused(self):
        self.approve_on_main("Good", "agent", "human")
        (self.root / "vault/MFG/Lp").mkdir()
        (self.root / "vault/AnalysisBase/Lp/Tails.md").rename(self.root / "vault/MFG/Lp/Tails.md")
        self.commit("move")
        record = self.fake_compute(self.root)[0]["Tails"]
        project.save_review(self.root, "Tails", {"kind": "agent", "fingerprint": record["fingerprint"]})
        self.commit("audit")
        self.worker_commits(SOLUTION)
        self.refused("T", None, text="Tails still needs: panel")

    def test_file_outside_the_packet_is_refused(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, "lean/AnalysisBase/Lp/Other.lean")
        self.refused("T", None, text="Other.lean")
        self.assertEqual(self.gate_calls, [])

    def test_delegating_changes_the_task_records_only_inside_the_records_lock(self):
        held = []
        own = mfg.own_tasks

        def owning(*args, **kwargs):
            held.append(mfg.buildlock.mine(mfg.buildlock.holder(kind="records"), "records"))
            return own(*args, **kwargs)
        with mock.patch.object(mfg, "own_tasks", owning):
            self.assertEqual(self.quiet(mfg.delegate, self.root, "T"), 0)
        self.assertEqual(held, [True])
        self.assertIsNone(mfg.buildlock.holder(kind="records"))
        self.assertEqual(git(self.root, "status", "--porcelain", "--untracked-files=no"), "")

    def test_a_rename_out_of_the_trusted_layer_is_refused(self):
        self.audit_tails()
        clone_made = self.quiet(mfg.delegate, self.root, "T")
        self.assertEqual(clone_made, 0)
        clone = mfg.delegated_workspace("T")
        (clone / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (clone / "Challenges/AnalysisBase/Lp/T.json").rename(clone / SOLUTION)
        self.commit("rename", clone)
        self.refused("T", None, text="T.json")

    def test_failing_gate_is_refused(self):
        self.audit_tails()
        self.worker_commits(SOLUTION)
        self.gate = 1
        self.refused("T", None, text="failed the gates")
        self.assertEqual(self.task()["status"], "claimed")

    def test_a_crash_in_the_gates_is_a_refusal(self):
        self.audit_tails()
        self.worker_commits(SOLUTION)
        with mock.patch.object(mfg, "check", side_effect=RuntimeError("lake build failed")):
            self.refused("T", None, text="lake build failed")

    def test_trial_folder_is_removed_after_a_refusal(self):
        self.approve_on_main("Good", "agent", "human")
        self.worker_commits(SOLUTION)
        self.refused("T", None)
        self.assertEqual(list((mfg.work_root() / "trial-merge").iterdir()), [])

    def test_nothing_committed_is_refused(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.refused("T", None, text="nothing to land")

    def test_conflict_is_refused(self):
        self.audit_tails()
        self.worker_commits(SOLUTION)
        (self.root / SOLUTION).write_text("a different proof\n", encoding="utf-8")
        self.commit("a conflicting commit on main")
        self.refused("T", None, text="doesn't merge cleanly")

    def test_dirty_main_is_refused(self):
        self.worker_commits(SOLUTION)
        (self.root / "tasks/T.toml").write_text("id = \"T\"\n", encoding="utf-8")
        # A refusal that passes by itself, which the queue tries again.
        self.assertEqual(self.quiet(mfg.land, self.root, "T", None), mfg.TRANSIENT)
        self.assertIn("uncommitted", self.err.getvalue())

    def test_a_packet_marked_not_to_land_is_refused(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        self.not_for_landing()
        self.refused("T", None, text="land = false")

    def test_only_main_can_land(self):
        git(self.root, "switch", "-q", "-c", "other")
        self.refused("T", None, text="from main")

    def test_task_and_branch_cant_both_be_named(self):
        self.assertEqual(self.quiet(mfg.land, self.root, "T", "proof/x"), 2)
        self.assertEqual(self.quiet(mfg.land, self.root, None, None), 2)

    def test_delegated_work_cant_land_as_a_branch(self):
        self.worker_commits(SOLUTION)
        self.quiet(mfg.fetch_delegated, self.root, "T")
        self.refused(None, "work/T", text="by its task")

    def test_unknown_branch_is_refused(self):
        self.refused(None, "proof/none", text="no branch")

    def test_proof_branch_cant_bring_its_own_reviews(self):
        record = self.fake_compute(self.root)[0]["Tails"]
        git(self.root, "switch", "-q", "-c", "proof/forged")
        project.save_review(self.root, "Tails", {"kind": "human", "by": "x", "fingerprint": record["fingerprint"]})
        (self.root / SOLUTION).write_text("proof\n", encoding="utf-8")
        self.commit("forge")
        git(self.root, "switch", "-q", "main")
        self.refused(None, "proof/forged", text="reviews/Tails.json")
        self.assertIn("a person approves on main", self.err.getvalue())
        self.assertEqual(self.gate_calls, [])

    def branch_with_an_audit(self, text=COMPARISON, later="", **fields):
        """A proof branch that also brings the audit of the note it proves, as `audit` records it."""
        self.approve_on_main("Good", "agent", "human")
        record = self.fake_compute(self.root)[0]["Tails"]
        git(self.root, "switch", "-q", "-c", "proof/audited")
        (self.root / "reviews/Tails.comparison.md").write_text(text + later, encoding="utf-8")
        project.save_review(self.root, "Tails", {
            "kind": "agent", "system": "codex", "family": "openai", "fingerprint": record["fingerprint"],
            "comparison": "reviews/Tails.comparison.md",
            "comparison_sha256": mfg.hashlib.sha256(text.encode("utf-8")).hexdigest(), **fields})
        (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (self.root / SOLUTION).write_text("proof\n", encoding="utf-8")
        self.commit("proof and audit")
        git(self.root, "switch", "-q", "main")

    def test_a_proof_branch_brings_the_audit_of_its_own_note(self):
        self.branch_with_an_audit()
        outcome = self.quiet(mfg.land, self.root, None, "proof/audited")
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertEqual(self.fake_compute(self.root)[0]["Tails"]["valid_reviews"], ["agent"])

    def test_a_brought_audit_by_the_authors_family_is_refused(self):
        self.branch_with_an_audit(system="claude", family="anthropic")
        self.refused(None, "proof/audited", text="isn't independent")

    def test_a_brought_audit_of_another_version_is_refused(self):
        self.branch_with_an_audit(fingerprint="0" * 64)
        self.refused(None, "proof/audited", text="another version")

    def test_a_brought_comparison_changed_after_its_audit_is_refused(self):
        self.branch_with_an_audit(later="\nAn afterthought.\n")
        self.refused(None, "proof/audited", text="isn't the text the audit passed")

    def test_a_brought_comparison_that_fails_is_refused(self):
        self.branch_with_an_audit(text=COMPARISON.replace("PASS", "FAIL"))
        self.refused(None, "proof/audited", text="doesn't record a passing audit")

    def test_a_branch_cant_rewrite_reviews_already_on_main(self):
        self.approve_on_main("Good", "agent", "human")
        git(self.root, "switch", "-q", "-c", "proof/rewrite")
        (self.root / "reviews/Good.json").write_text("[]\n", encoding="utf-8")
        self.commit("withdraw an approval")
        git(self.root, "switch", "-q", "main")
        self.refused(None, "proof/rewrite", text="changes or removes reviews already on main")

    def test_a_comparison_with_no_audit_is_refused(self):
        git(self.root, "switch", "-q", "-c", "proof/stray")
        (self.root / "reviews").mkdir(exist_ok=True)
        (self.root / "reviews/Tails.comparison.md").write_text(COMPARISON, encoding="utf-8")
        self.commit("a comparison alone")
        git(self.root, "switch", "-q", "main")
        self.refused(None, "proof/stray", text="belongs to no audit")

    def test_a_branch_still_cant_bring_refutations(self):
        self.assertEqual(mfg.branch_reviews(["refutations/Tails.json", "reviews/x/y.json"]), [])

    def test_proof_branch_cant_change_tools_tasks_or_pins(self):
        for path in ("tools/mfg.py", "tasks/T.toml", "lean-toolchain", "delegated/T/packet.toml"):
            self.assertEqual(mfg.protected_paths([path]), [path])
        self.assertEqual(mfg.protected_paths([SOLUTION, "vault/AnalysisBase/Lp/Tails.md"]), [])

    def branch_with_tasks(self, change):
        """A proof branch that adds the note Extra and changes task records with `change`, on a main
        whose tasks follow the project's template and include U, which names no note yet."""
        template = Path(__file__).resolve().parent.parent / "tasks" / "_template.toml"
        shutil.copy(template, self.root / "tasks" / "_template.toml")
        self.write_task("U")
        self.commit("template and a task with no note")
        git(self.root, "switch", "-q", "-c", "proof/tasks")
        self.write_note("Extra", note_text("theorem", [], "Extra holds."))
        change(self.root / "tasks")
        self.commit("note and tasks")
        git(self.root, "switch", "-q", "main")

    def full_task(self, folder, name, **fields):
        text = (folder / "_template.toml").read_text(encoding="utf-8")
        for key, value in {"id": name, "part": "AnalysisBase", "chapter": "Lp", **fields}.items():
            text = text.replace(f'{key} = ""', f"{key} = {json.dumps(value)}", 1)
        (folder / f"{name}.toml").write_text(text, encoding="utf-8")

    def test_a_proof_branch_brings_the_task_of_its_own_note(self):
        self.branch_with_tasks(lambda folder: self.full_task(folder, "EXTRA", note="Extra"))
        outcome = self.quiet(mfg.land, self.root, None, "proof/tasks")
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertEqual(self.task("EXTRA")["note"], "Extra")

    def test_a_brought_task_naming_a_missing_note_is_refused(self):
        self.branch_with_tasks(lambda folder: self.full_task(folder, "EXTRA", note="Nowhere"))
        self.refused(None, "proof/tasks", text="tasks/EXTRA.toml: field note names Nowhere")
        self.assertEqual(self.gate_calls, [])

    def test_a_brought_task_not_of_the_templates_form_is_refused(self):
        self.branch_with_tasks(lambda folder: self.full_task(folder, "EXTRA", note="Extra",
                                                             part="Elsewhere"))
        self.refused(None, "proof/tasks", text="tasks/EXTRA.toml: field part is 'Elsewhere'")

    def test_a_branch_points_a_task_on_main_at_its_note(self):
        self.branch_with_tasks(lambda folder: self.write_task("U", note="Extra"))
        outcome = self.quiet(mfg.land, self.root, None, "proof/tasks")
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertEqual(self.task("U")["note"], "Extra")

    def test_a_branch_cant_change_a_planning_field_of_a_task(self):
        self.branch_with_tasks(lambda folder: self.write_task("U", stage="proof", note="Extra"))
        self.refused(None, "proof/tasks", text="tasks/U.toml: field stage changes")
        self.assertNotIn("field note", self.err.getvalue())

    def test_a_branch_cant_delete_a_task(self):
        self.branch_with_tasks(lambda folder: (folder / "U.toml").unlink())
        self.refused(None, "proof/tasks", text="tasks/U.toml is deleted")

    def test_a_branch_still_cant_change_the_task_template(self):
        self.assertEqual(mfg.branch_tasks(["tasks/_template.toml", "tasks/A.md", "tasks/a/B.toml"]),
                         [])

    def test_an_unrelated_proved_note_without_an_audit_doesnt_block(self):
        (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (self.root / SOLUTION).write_text("landed earlier\n", encoding="utf-8")
        self.write_ledger(self.root)
        self.commit("an earlier landing")
        self.worker_commits("lean/AnalysisBase/Lp/Unrelated.lean", branch="proof/unrelated")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "proof/unrelated"), 0, self.err.getvalue())


class LandTests(Repository):
    def land_it(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        outcome = self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())

    def test_foundation_theorem_lands_with_only_the_audit(self):
        self.land_it()
        self.assertTrue((self.root / SOLUTION).exists())
        self.assertIn("Tails", self.fake_compute(self.root)[0])
        self.assertEqual(self.fake_compute(self.root)[0]["Tails"]["valid_reviews"], ["agent"])

    def test_merges_without_fast_forward(self):
        self.land_it()
        merges = git(self.root, "log", "--merges", "--format=%s")
        self.assertIn("merge work/T", merges)

    def test_records_and_generated_files_are_committed(self):
        self.land_it()
        self.assertEqual(git(self.root, "status", "--porcelain", "--untracked-files=no"), "")
        self.assertEqual(self.task()["status"], "done")
        self.assertEqual(self.task()["stage"], "done")
        self.assertEqual(self.task()["attempts"], 1)
        self.assertIn("proof checked", (self.root / "docs/ledger.csv").read_text(encoding="utf-8"))

    def test_gates_see_the_task_already_closed(self):
        seen = []
        def gate(root, base, pdf=True):
            seen.append(project.load_tasks(root)["T"]["status"])
            self.write_ledger(root)
            return 0
        self.audit_tails()
        self.worker_commits(SOLUTION)
        with mock.patch.object(mfg, "check", gate):
            self.assertEqual(self.quiet(mfg.land, self.root, "T", None), 0)
        self.assertEqual(seen, ["done"])

    def test_gates_are_given_the_old_main_for_the_trusted_layer(self):
        self.audit_tails()
        self.worker_commits(SOLUTION)
        head = self.main_head()
        self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(self.gate_calls[0][1], head)

    def test_never_pushes(self):
        bare = self.home / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", str(bare)], check=True)
        git(self.root, "remote", "add", "origin", str(bare))
        git(self.root, "push", "-q", "origin", "main")
        before = git(bare, "rev-parse", "main")
        self.land_it()
        self.assertEqual(git(bare, "rev-parse", "main"), before)

    def test_ordinary_branch_lands_and_closes_the_note_task(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, branch="proof/t")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "proof/t"), 0, self.err.getvalue())
        self.assertEqual(self.task()["status"], "done")

    def test_ordinary_branch_unaudited_is_refused(self):
        self.approve_on_main("Good", "agent", "human")
        self.worker_commits(SOLUTION, branch="proof/t")
        self.refused(None, "proof/t", text="still needs: agent")

    def test_attempts_are_kept_when_landing(self):
        self.write_task("T", attempts=2, note="Tails", challenge=CHALLENGE)
        self.commit("two attempts")
        self.land_it()
        self.assertEqual(self.task()["attempts"], 2)

    def test_a_packet_with_several_tasks_closes_those_it_proves(self):
        self.write_task("Other", note="Holder")
        self.write_task("Later", note="Unproved")
        self.write_note("Unproved", note_text("theorem", ["Base.none"], "Not yet.", task="Later"))
        self.write_packet(tasks=("T", "Other", "Later"))
        self.commit("more tasks")
        self.land_it()
        self.assertEqual(self.task("T")["status"], "done")
        self.assertEqual(self.task("Other")["status"], "done")
        self.assertEqual(self.task("Later")["status"], "claimed")

    def test_a_landing_doesnt_build_the_pdfs_and_says_they_are_out_of_date(self):
        built = []
        with mock.patch.object(mfg, "build_book", lambda root, args: built.append(1) or 0):
            self.land_it()
        self.assertEqual([call[2] for call in self.gate_calls], [False])
        self.assertEqual(built, [], "the landing built the PDFs while holding the slot")
        self.assertIn("The PDFs are out of date", self.out.getvalue())
        self.assertIn("mfg.py book --all", self.out.getvalue())

    def test_a_landing_prints_and_logs_its_phase_times(self):
        self.land_it()
        text = self.out.getvalue()
        for name in ("build and export, before the gates", "records commit", "fast-forward", "total"):
            self.assertIn(name, text)  # The whole landing is timed, not only its gates.
        log = (self.home / "WorkLocal/lean4mfg/logs/landing-phases.log").read_text(encoding="utf-8")
        self.assertIn("Phase times for landing work/T", log)
        self.assertIn("fast-forward", log)

    def test_the_timer_collects_the_phases_a_check_runs(self):
        with mfg.phase_timing("a test") as timer:
            with mfg.timed("one"):
                pass
            mfg.timing("two", lambda: 0)()
        self.assertEqual([name for name, _ in timer.rows], ["one", "two"])
        self.assertIsNone(mfg.PHASES)
        with mfg.timed("nobody listens"):  # Outside a timer, timing is a no-op.
            pass

    def test_a_landings_replay_is_settled_after_main_has_moved_and_knows_a_refusal(self):
        """Receipts and the backstop's records are written by `finish_landing_replay`, which must
        be told truly whether the landing reached main, and run once main has it."""
        seen = []

        def finish(trial, plan, landed):
            seen.append((trial.is_dir(), plan["label"], landed,
                         git(self.root, "log", "-1", "--format=%s"), mfg.PHASES is not None))
        self.gate = 1
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        with mock.patch.object(mfg, "finish_landing_replay", finish):
            self.assertEqual(self.quiet(mfg.land, self.root, "T", None), 1)
            self.assertEqual([row[2] for row in seen], [False])  # Refused: nothing may be written.
            self.gate = 0
            self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(len(seen), 2)
        there, label, landed, head, timed = seen[1]
        self.assertEqual((there, label, landed, timed), (True, "work/T", True, True))
        self.assertIn("update records for work/T", head)  # Main already has the landing.

    def test_the_gates_of_a_landing_run_as_a_landing_and_a_plain_check_does_not(self):
        seen = []
        real = self.fake_check

        def check(root, base, pdf=True):
            seen.append(dict(mfg.LANDING or {}))
            return real(root, base, pdf)
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        with mock.patch.object(mfg, "check", check):
            self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(seen, [{"label": "work/T"}])
        self.assertIsNone(mfg.LANDING)

    def test_a_landing_in_a_tree_with_no_built_checker_runs_no_shadow_replay(self):
        with mock.patch.object(mfg, "incremental_replay", side_effect=AssertionError("ran")):
            self.land_it()
        self.assertNotIn("shadow", self.out.getvalue() + self.err.getvalue())

    def test_the_replays_own_times_join_the_phases_and_a_bad_file_is_ignored(self):
        timings = self.root / "replay-timings.json"
        with mfg.phase_timing("a test") as timer:
            mfg.replay_phases(timings)  # Missing.
            timings.write_text("{not json", encoding="utf-8")
            mfg.replay_phases(timings)
            timings.write_text('{"seconds": {"read": 1.5, "import": 2}}', encoding="utf-8")
            mfg.replay_phases(timings)  # Incomplete: nothing is added.
            self.assertEqual(timer.rows, [])
            timings.write_text('{"seconds": {"read": 1.5, "import": 2, "compare": 0.1, "replay": 30,'
                               ' "total": 33.6}, "declarations": 3, "modules": []}', encoding="utf-8")
            mfg.replay_phases(timings)
        self.assertEqual(timer.rows, [("replay: read", 1.5), ("replay: import", 2.0),
                                      ("replay: compare", 0.1), ("replay: replay", 30.0)])
        mfg.replay_phases(timings)  # Outside a timer, nothing happens.

    def comparison_on_main(self, text="Verdict: PASS\n"):
        path = self.root / "reviews/Tails.comparison.md"
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_an_uncommitted_comparison_doesnt_block_and_is_left_alone(self):
        path = self.comparison_on_main()
        self.commit("a comparison")
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        path.write_text("Verdict: FAIL, being rewritten by an audit run\n", encoding="utf-8")
        outcome = self.quiet(mfg.land, self.root, "T", None)
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertIn("Leaving alone", self.out.getvalue())
        self.assertEqual(path.read_text(encoding="utf-8"), "Verdict: FAIL, being rewritten by an audit run\n")
        self.assertEqual(git(self.root, "status", "--porcelain", "--untracked-files=no"),
                         "M reviews/Tails.comparison.md")
        self.assertNotIn("reviews/Tails.comparison.md",
                         git(self.root, "diff", "--name-only", "HEAD~2", "HEAD"))

    def test_other_uncommitted_changes_still_refuse(self):
        path = self.comparison_on_main()
        (self.root / "reviews/Tails.json").write_text("[]\n", encoding="utf-8")
        self.commit("a comparison and a record")
        self.worker_commits(SOLUTION)
        path.write_text("changed\n", encoding="utf-8")
        (self.root / "reviews/Tails.json").write_text("[{}]\n", encoding="utf-8")
        self.refused("T", None, text="reviews/Tails.json")
        self.assertNotIn("comparison", self.err.getvalue())

    def test_a_landing_that_changes_an_uncommitted_comparison_is_refused(self):
        path = self.comparison_on_main()
        self.write_packet(allowed=(SOLUTION, REPORT, "reviews/Tails.comparison.md"))
        self.commit("a comparison, which the packet may change")
        self.audit_tails()
        self.worker_commits(SOLUTION, "reviews/Tails.comparison.md")
        path.write_text("an audit run's rewrite\n", encoding="utf-8")
        self.refused("T", None, text="uncommitted on main")
        self.assertEqual(path.read_text(encoding="utf-8"), "an audit run's rewrite\n")

    def test_task_without_a_note_closes(self):
        self.write_task("Trial")
        self.write_packet(tasks=("Trial",), allowed=("docs/TRIAL.md",))
        self.commit("a trial")
        self.worker_commits("docs/TRIAL.md")
        self.assertEqual(self.quiet(mfg.land, self.root, "T", None), 0, self.err.getvalue())
        self.assertEqual(self.task("Trial")["status"], "done")

    def trial_packet(self):
        self.write_task("Trial")
        self.write_packet(tasks=("Trial",), allowed=("docs/TRIAL.md", REPORT))
        self.commit("a trial")

    def test_a_branch_that_brings_a_packets_report_closes_its_tasks(self):
        self.trial_packet()
        self.worker_commits("docs/TRIAL.md", REPORT, branch="batch/t")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "batch/t"), 0, self.err.getvalue())
        task = self.task("Trial")
        self.assertEqual((task["stage"], task["status"], task["attempts"]), ("done", "done", 1))
        self.assertEqual(task["owner_system"], self.assigned_to)
        self.assertEqual(task["owner_worker"], f"{self.assigned_to}-T")

    def test_a_branch_without_the_report_leaves_the_packets_tasks(self):
        self.trial_packet()
        self.worker_commits("docs/TRIAL.md", branch="batch/t")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "batch/t"), 0, self.err.getvalue())
        self.assertEqual(self.task("Trial")["status"], "open")

    def test_a_branch_never_closes_the_tasks_of_a_packet_not_for_landing(self):
        self.trial_packet()
        self.not_for_landing()
        self.worker_commits("docs/TRIAL.md", REPORT, branch="batch/t")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "batch/t"), 0, self.err.getvalue())
        self.assertEqual(self.task("Trial")["status"], "open")

    def test_a_branch_leaves_open_a_packet_task_whose_note_it_does_not_prove(self):
        self.write_packet(allowed=("docs/TRIAL.md", REPORT))  # Its task T names the note Tails.
        self.commit("a packet with a proof task")
        self.worker_commits("docs/TRIAL.md", REPORT, branch="batch/t")
        self.assertEqual(self.quiet(mfg.land, self.root, None, "batch/t"), 0, self.err.getvalue())
        self.assertEqual(self.task()["status"], "open")
        self.assertIn("stays open", self.out.getvalue())


class LandManyTests(Repository):
    OTHER = "lean/AnalysisBase/Lp/U.lean"

    def second_packet(self, path=None, allowed=None):
        """A second delegated task, U, with no note, whose clone commits one file."""
        path = path or self.OTHER
        self.write_task("U")
        (self.root / "delegated/U").mkdir(parents=True)
        (self.root / "delegated/U/packet.toml").write_text(
            f'id = "U"\nassigned_to = "{self.assigned_to}"\ntasks = ["U"]\n'
            f"allowed_paths = {json.dumps([allowed or path])}\n", encoding="utf-8")
        self.commit("a second packet")
        self.quiet(mfg.delegate, self.root, "U")
        target = mfg.delegated_workspace("U") / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("more\n", encoding="utf-8")
        self.commit("work", mfg.delegated_workspace("U"))

    def test_two_tasks_land_together_on_one_run_of_the_gates(self):
        self.audit_tails()
        self.second_packet()
        self.worker_commits(SOLUTION, REPORT)
        outcome = self.quiet(mfg.land_many, self.root, ["T", "U"])
        self.assertEqual(outcome, 0, self.out.getvalue() + self.err.getvalue())
        self.assertTrue((self.root / SOLUTION).exists() and (self.root / self.OTHER).exists())
        self.assertEqual(len(self.gate_calls), 1)
        self.assertEqual((self.task("T")["status"], self.task("U")["status"]), ("done", "done"))
        merges = git(self.root, "log", "--merges", "--format=%s")
        self.assertIn("merge work/T", merges)
        self.assertIn("merge work/U", merges)
        self.assertEqual(git(self.root, "status", "--porcelain", "--untracked-files=no"), "")

    def test_one_unaudited_note_refuses_them_all(self):
        self.approve_on_main("Good", "agent", "human")
        self.second_packet()
        self.worker_commits(SOLUTION)
        self.refused(["T", "U"], text="Tails still needs: agent", function=mfg.land_many)
        self.assertFalse((self.root / self.OTHER).exists())

    def test_a_file_outside_one_packet_refuses_them_all_before_any_gate(self):
        self.audit_tails()
        self.second_packet(allowed="lean/AnalysisBase/Lp/V.lean")
        self.worker_commits(SOLUTION)
        self.refused(["T", "U"], text="allowed files of U", function=mfg.land_many)
        self.assertEqual(self.gate_calls, [])

    def test_two_tasks_changing_the_same_file_are_refused(self):
        self.audit_tails()
        self.second_packet(path=SOLUTION)
        self.worker_commits(SOLUTION)
        self.refused(["T", "U"], text="both change", function=mfg.land_many)

    def test_a_failing_gate_lands_none(self):
        self.audit_tails()
        self.second_packet()
        self.worker_commits(SOLUTION)
        self.gate = 1
        self.refused(["T", "U"], text="failed the gates", function=mfg.land_many)

    def test_a_task_named_twice_is_refused(self):
        self.assertEqual(self.quiet(mfg.land_many, self.root, ["T", "T"]), 2)


class LandBranchesTests(Repository):
    OTHER = "lean/AnalysisBase/Lp/U.lean"

    def other_branch(self, path=None, branch="proof/u"):
        git(self.root, "switch", "-q", "-c", branch)
        target = self.root / (path or self.OTHER)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("more\n", encoding="utf-8")
        self.commit("other work")
        git(self.root, "switch", "-q", "main")

    def land_branches(self, *branches):
        return self.quiet(mfg.land_branches, self.root, list(branches))

    def test_two_branches_land_together_on_one_run_of_the_gates(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, branch="proof/t")
        self.other_branch()
        self.assertEqual(self.land_branches("proof/t", "proof/u"), 0,
                         self.out.getvalue() + self.err.getvalue())
        self.assertTrue((self.root / SOLUTION).exists() and (self.root / self.OTHER).exists())
        self.assertEqual(len(self.gate_calls), 1)
        merges = git(self.root, "log", "--merges", "--format=%s")
        self.assertIn("merge proof/t", merges)
        self.assertIn("merge proof/u", merges)
        self.assertEqual(self.task()["status"], "done")

    def test_branches_that_conflict_are_refused_and_the_later_one_named(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, branch="proof/t")
        self.other_branch(path=SOLUTION)
        self.refused(["proof/t", "proof/u"], text="proof/u doesn't merge cleanly",
                     function=mfg.land_branches)
        self.assertEqual(self.gate_calls, [])

    def test_a_failing_gate_lands_no_branch(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, branch="proof/t")
        self.other_branch()
        self.gate = 1
        self.refused(["proof/t", "proof/u"], text="failed the gates", function=mfg.land_branches)
        self.assertIn("one at a time", self.err.getvalue())
        self.assertFalse((self.root / self.OTHER).exists())

    def test_one_unaudited_note_refuses_the_whole_batch(self):
        self.approve_on_main("Good", "agent", "human")
        self.worker_commits(SOLUTION, branch="proof/t")
        self.other_branch()
        self.refused(["proof/t", "proof/u"], text="still needs: agent", function=mfg.land_branches)
        self.assertFalse((self.root / self.OTHER).exists())

    def test_delegated_missing_and_repeated_branches_are_refused(self):
        self.other_branch()
        self.refused(["proof/u", "work/T"], text="delegated work", function=mfg.land_branches)
        self.refused(["proof/u", "proof/none"], text="no branch named", function=mfg.land_branches)
        self.assertEqual(self.land_branches("proof/u", "proof/u"), 2)


class RecordTests(Repository):
    assigned_to = "antigravity"

    def test_delegate_records_the_owner_and_an_attempt(self):
        self.assertEqual(self.quiet(mfg.delegate, self.root, "T"), 0)
        task = self.task()
        self.assertEqual((task["status"], task["owner_system"], task["attempts"]), ("claimed", "antigravity", 1))
        self.assertEqual(git(self.root, "status", "--porcelain", "--untracked-files=no"), "")

    def test_delegate_updates_every_task_in_the_packet(self):
        self.write_task("Other", note="Holder")
        self.write_packet(tasks=("T", "Other"))
        self.commit("two")
        self.quiet(mfg.delegate, self.root, "T")
        self.assertEqual(self.task("Other")["owner_system"], "antigravity")
        self.assertEqual(self.task("T")["owner_system"], "antigravity")

    def test_delegate_refuses_exhausted_attempts_and_makes_no_clone(self):
        self.write_task("T", attempts=3, note="Tails", challenge=CHALLENGE)
        self.commit("three")
        self.refused("T", text="3 attempts", function=mfg.delegate)
        self.assertFalse(mfg.delegated_workspace("T").exists())

    def test_packet_naming_a_missing_task_is_refused(self):
        self.write_packet(tasks=("Nothing",))
        with self.assertRaises(SystemExit):
            self.quiet(mfg.delegate, self.root, "T")

    def test_failing_collect_counts_the_next_attempt_of_a_manual_system(self):
        self.worker_commits(SOLUTION)
        self.gate = 1
        self.assertEqual(self.quiet(mfg.collect, self.root, "T"), 1)
        self.assertIn("failed the gates", self.err.getvalue())
        self.assertEqual(self.task()["attempts"], 2)

    def test_collect_commits_only_task_records(self):
        self.worker_commits(SOLUTION)
        self.gate = 1
        before = self.main_head()
        self.assertEqual(self.quiet(mfg.collect, self.root, "T"), 1)
        changed = git(self.root, "diff", "--name-only", before, "HEAD").splitlines()
        self.assertEqual(changed, ["tasks/T.toml"])
        self.assertFalse((self.root / SOLUTION).exists())

    def test_collect_refuses_outside_files_and_counts_it(self):
        self.worker_commits("lean/AnalysisBase/Lp/Other.lean")
        self.assertEqual(self.quiet(mfg.collect, self.root, "T"), 1)
        self.assertIn("Other.lean", self.err.getvalue())
        self.assertEqual(self.task()["attempts"], 2)

    def test_passing_collect_counts_nothing_and_doesnt_merge(self):
        self.worker_commits(SOLUTION)
        self.assertEqual(self.quiet(mfg.collect, self.root, "T"), 0, self.err.getvalue())
        self.assertEqual(self.task()["attempts"], 1)
        self.assertFalse((self.root / SOLUTION).exists())

    def test_attempts_stop_at_the_limit_and_never_fall(self):
        self.worker_commits(SOLUTION)
        self.gate = 1
        seen = []
        for _ in range(4):
            self.quiet(mfg.collect, self.root, "T")
            seen.append(self.task()["attempts"])
        self.assertEqual(seen, [2, 3, 3, 3])
        self.assertIn("needs a person's decision", self.out.getvalue())

    def test_commit_records_leaves_untracked_vault_files_alone(self):
        (self.root / "vault/.obsidian").mkdir()
        (self.root / "vault/.obsidian/app.json").write_text("{}", encoding="utf-8")
        self.write_task("T", attempts=1, note="Tails", challenge=CHALLENGE)
        mfg.commit_records(self.root, "records")
        self.assertIn(".obsidian", git(self.root, "status", "--porcelain"))
        self.assertIn("tasks/T.toml", git(self.root, "show", "--name-only", "--format=", "HEAD"))


class RecordCommitTests(Repository):
    """A record commit takes the operation's own files, and leaves everyone else's work alone."""

    def committed(self):
        return sorted(git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines())

    def test_one_audit_commits_its_own_files_and_nothing_unfinished(self):
        other = self.root / "reviews/Good.comparison.md"
        other.parent.mkdir(exist_ok=True)
        other.write_text("Verdict: PASS\n", encoding="utf-8")
        (self.root / "tools").mkdir(exist_ok=True)
        (self.root / "tools/x.py").write_text("one\n", encoding="utf-8")
        self.commit("another auditor's comparison, and a tool")
        other.write_text("Verdict: FAIL, half written\n", encoding="utf-8")
        (self.root / "reviews/Holder.comparison.md").write_text("a draft\n", encoding="utf-8")
        note = project.load_notes(self.root)["Good"].path
        edited = note.read_text(encoding="utf-8").replace("## Statement", "## Statement\n\nA draft.")
        self.assertNotEqual(edited, note.read_text(encoding="utf-8"))
        note.write_text(edited, encoding="utf-8")
        (self.root / "tools/x.py").write_text("two\n", encoding="utf-8")
        git(self.root, "add", "tools/x.py")
        # The audit's own files: its record, its comparison, and the regenerated ledger.
        (self.root / "reviews/Tails.comparison.md").write_text("Verdict: PASS\n", encoding="utf-8")
        project.save_review(self.root, "Tails", {"kind": "agent", "fingerprint": "f"})
        ledger = self.root / "docs/ledger.csv"
        ledger.write_text(ledger.read_text(encoding="utf-8") + "\n", encoding="utf-8")
        self.quiet(mfg.commit_records, self.root, "audit Tails", owned=("reviews/Tails.comparison.md",))
        self.assertEqual(self.committed(), ["docs/ledger.csv", "reviews/Tails.comparison.md",
                                            "reviews/Tails.json"])
        status = git(self.root, "status", "--porcelain")
        self.assertIn("M reviews/Good.comparison.md", status)
        self.assertIn("?? reviews/Holder.comparison.md", status)
        self.assertIn("M  tools/x.py", status, "what was staged stays staged, and uncommitted")
        self.assertIn(note.relative_to(self.root).as_posix(), status)
        self.assertIn("Left uncommitted", self.out.getvalue())

    def test_a_note_whose_generated_section_alone_changed_is_committed(self):
        note = project.load_notes(self.root)["Good"].path
        text = note.read_text(encoding="utf-8").split(project.GENERATED_START)[0].rstrip()
        note.write_text(f"{text}\n\n{project.GENERATED_START}\nnew\n{project.GENERATED_END}\n",
                        encoding="utf-8")
        self.quiet(mfg.commit_records, self.root, "records")
        self.assertEqual(self.committed(), [note.relative_to(self.root).as_posix()])
        self.assertEqual(git(self.root, "status", "--porcelain"), "")

    def test_proof_records_are_committed_and_prose_is_left(self):
        folder = self.root / "vault/_proofs/AnalysisBase/Lp"
        folder.mkdir(parents=True)
        record = (f'---\nnote: "{{0}}"\n---\n\n{project.GENERATED_START}\n{{1}}\n'
                  f'{project.GENERATED_END}\n')
        prose = record + "\n## Proof\n\n{2}\n"
        (folder / "Old.proof.md").write_text(record.format("Old", "old"), encoding="utf-8")
        (folder / "Gone.proof.md").write_text(record.format("Gone", "x"), encoding="utf-8")
        (folder / "W.proof.md").write_text(prose.format("W", "a", "By hand."), encoding="utf-8")
        (folder / "V.proof.md").write_text(prose.format("V", "a", "By hand."), encoding="utf-8")
        (folder / "R.proof.md").write_text(record.format("R", "r"), encoding="utf-8")
        (folder / "A.proof.md").write_text(record.format("A", "a"), encoding="utf-8")
        (folder / "J.proof.md").write_text(record.format("J", "j"), encoding="utf-8")
        (folder / "J.proof.json").write_text("{}\n", encoding="utf-8")
        self.commit("proof pages")
        (folder / "New.proof.md").write_text(record.format("New", "new"), encoding="utf-8")
        (folder / "Old.proof.md").write_text(record.format("Old", "rewritten"), encoding="utf-8")
        (folder / "Gone.proof.md").unlink()
        # A written proof whose generated part alone changed, and one whose prose was edited.
        (folder / "W.proof.md").write_text(prose.format("W", "b", "By hand."), encoding="utf-8")
        (folder / "V.proof.md").write_text(prose.format("V", "a", "Edited."), encoding="utf-8")
        # Someone has started writing over a record, and a new page of prose isn't the tools'.
        (folder / "R.proof.md").write_text(prose.format("R", "r", "Begun."), encoding="utf-8")
        above = record.format("A", "a").replace("\n\n<!--", "\n\nBegun above.\n\n<!--", 1)
        (folder / "A.proof.md").write_text(above, encoding="utf-8")
        # A written proof by its `.proof.json`, though it has no prose yet, is not a record.
        (folder / "J.proof.md").write_text(record.format("J", "j").replace("note", "noted"),
                                           encoding="utf-8")
        (folder / "Begun.proof.md").write_text(prose.format("Begun", "a", "Draft."),
                                               encoding="utf-8")
        self.quiet(mfg.commit_records, self.root, "records")
        where = "vault/_proofs/AnalysisBase/Lp/"
        committed = git(self.root, "show", "--name-only", "--no-renames", "--format=", "HEAD")
        self.assertEqual(sorted(committed.splitlines()), [where + n for n in (
            "Gone.proof.md", "New.proof.md", "Old.proof.md", "W.proof.md")])
        status = git(self.root, "status", "--porcelain")
        self.assertIn(f"M {where}V.proof.md", status)
        self.assertIn(f"M {where}R.proof.md", status)
        self.assertIn(f"M {where}A.proof.md", status)
        self.assertIn(f"M {where}J.proof.md", status)
        self.assertIn(f"?? {where}Begun.proof.md", status)
        self.assertIn("Left uncommitted", self.out.getvalue())

    def test_nothing_to_record_commits_nothing(self):
        (self.root / "reviews").mkdir(exist_ok=True)
        (self.root / "reviews/Good.comparison.md").write_text("a draft\n", encoding="utf-8")
        before = self.main_head()
        self.quiet(mfg.commit_records, self.root, "records")
        self.assertEqual(self.main_head(), before)


class ExportMarkerTests(Repository):
    """The marker names the inputs an export was made from, and is there only if it's whole."""

    def marker(self):
        return mfg.state_dir(self.root) / "inputs.sha"

    def setUp(self):
        super().setUp()
        (self.root / "lakefile.toml").write_text('[[require]]\nname = "mathlib"\n', encoding="utf-8")
        mfg.EXPORTED.clear()
        self.builds = self.exports = 0
        self.edit_during_export = False

        def work(root):
            def checks():
                self.exports += 1
                if self.edit_during_export:
                    self.edit_during_export = False
                    (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
                    (self.root / SOLUTION).write_text("edited meanwhile\n", encoding="utf-8")
                return {}
            return {"export:checks": checks}

        def build_all(root):
            self.builds += 1

        # These fakes write no export files: the refusal of an empty export has its own tests.
        for name, fake in (("export_work", work), ("build_all", build_all),
                           ("empty_exports", lambda root: []),
                           ("room_to_build", lambda *a, **k: True)):  # Not this machine's disk.
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)

    def test_results_for_earlier_inputs_are_never_marked_as_current(self):
        old = project.input_hash(self.root)
        (self.root / SOLUTION).parent.mkdir(parents=True, exist_ok=True)
        (self.root / SOLUTION).write_text("changed during the export\n", encoding="utf-8")
        self.marker().write_text(old, encoding="utf-8")
        with self.assertRaises(mfg.InputsChanged):
            mfg.finish_export(self.root, {"export:checks": {}}, old)
        self.assertFalse(self.marker().exists())
        self.assertNotIn(self.root.resolve(), mfg.EXPORTED)
        self.quiet(mfg.ensure_current, self.root)  # As a fresh process would find it.
        self.assertEqual((self.builds, self.exports), (1, 1))
        self.assertEqual(self.marker().read_text(encoding="utf-8"), project.input_hash(self.root))

    def test_an_edit_during_the_export_is_built_and_exported_again(self):
        self.edit_during_export = True
        self.quiet(mfg.ensure_current, self.root)
        self.assertEqual((self.builds, self.exports), (2, 2))
        self.assertEqual(self.marker().read_text(encoding="utf-8"), project.input_hash(self.root))
        self.quiet(mfg.ensure_current, self.root)
        self.assertEqual((self.builds, self.exports), (2, 2), "a current export isn't repeated")

    def test_an_export_that_stops_leaves_no_marker(self):
        self.quiet(mfg.ensure_current, self.root)
        self.assertTrue(self.marker().exists())

        def broken(root):
            def fail():
                raise RuntimeError("export failed")
            return {"export:checks": fail}
        with mock.patch.object(mfg, "export_work", broken), self.assertRaises(RuntimeError):
            mfg.export(self.root)
        self.assertFalse(self.marker().exists())


class AuditVerdictTests(unittest.TestCase):
    def test_a_single_clear_verdict_is_read(self):
        self.assertEqual(mfg.comparison_verdict("# T\n\n**Verdict: PASS for fidelity.**\n"), "PASS")
        self.assertEqual(mfg.comparison_verdict("Verdict: FAIL, since p = 1 breaks it.\n"), "FAIL")

    def test_no_verdict_or_a_mixed_one_doesnt_count(self):
        self.assertIsNone(mfg.comparison_verdict("Looks fine to me.\n"))
        self.assertIsNone(mfg.comparison_verdict("Verdict: PASS\nVerdict: FAIL\n"))
        self.assertIsNone(mfg.comparison_verdict("The verdict: PASSABLE\n"))


class DispatchTests(Repository):
    def setUp(self):
        super().setUp()
        self.assertEqual(self.quiet(mfg.delegate, self.root, "T"), 0, self.err.getvalue())

    def budget(self, text="runs_per_day = 2\n"):
        mfg.work_root().mkdir(parents=True, exist_ok=True)
        (mfg.work_root() / "budget.toml").write_text(text, encoding="utf-8")

    def dead_pid(self):
        process = subprocess.Popen(["true"])
        process.wait()
        return process.pid

    def logged(self, pid, time="2020-01-01T00:00:00+00:00"):
        logs = mfg.work_root() / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        with (logs / "dispatch.log").open("a", encoding="utf-8") as file:
            file.write(json.dumps({"time": time, "task": "T", "pid": pid, "log": "x"}) + "\n")

    def test_no_budget_is_refused_and_says_how_to_create_one(self):
        self.refused("T", True, text="runs_per_day = 3", function=mfg.dispatch)
        self.assertFalse((mfg.work_root() / "budget.toml").exists())

    def test_budget_of_zero_is_refused(self):
        self.budget("runs_per_day = 0\n")
        self.refused("T", True, text="doesn't allow a run", function=mfg.dispatch)

    def test_unreadable_budget_is_refused(self):
        self.budget("runs_per_day = \n")
        self.refused("T", True, text="can't be read", function=mfg.dispatch)

    def test_spent_budget_is_refused(self):
        self.budget("runs_per_day = 1\n")
        today = mfg.utc_now()
        self.logged(self.dead_pid(), time=today)
        self.refused("T", True, text="budget is used", function=mfg.dispatch)

    def test_yesterdays_runs_dont_count(self):
        self.budget("runs_per_day = 1\n")
        self.logged(self.dead_pid())
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True), 0, self.err.getvalue())

    def test_wrong_branch_is_refused(self):
        self.budget()
        git(mfg.delegated_workspace("T"), "switch", "-q", "-c", "elsewhere")
        self.refused("T", True, text="must be on work/T", function=mfg.dispatch)

    def test_missing_clone_is_refused(self):
        self.budget()
        shutil.rmtree(mfg.delegated_workspace("T"))
        self.refused("T", True, text="no clone", function=mfg.dispatch)

    def test_a_clone_that_can_push_is_refused(self):
        self.budget()
        git(mfg.delegated_workspace("T"), "remote", "set-url", "--push", "origin", str(self.root))
        self.refused("T", True, text="can push", function=mfg.dispatch)

    def test_attempts_exhausted_is_refused(self):
        self.budget()
        self.write_task("T", attempts=3, status="claimed", note="Tails", challenge=CHALLENGE)
        self.commit("three")
        self.refused("T", True, text="3 attempts", function=mfg.dispatch)

    def test_live_run_is_refused(self):
        self.budget()
        self.logged(os.getpid())
        self.refused("T", True, text="a run is live", function=mfg.dispatch)

    def test_finished_run_doesnt_block(self):
        self.budget()
        self.logged(self.dead_pid())
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True), 0, self.err.getvalue())

    def test_other_assignee_is_refused(self):
        self.assigned_to = "claude"
        self.write_packet()
        self.refused("T", True, text="only Codex", function=mfg.dispatch)

    def test_dry_run_prints_the_exact_command_and_starts_nothing(self):
        self.budget()
        self.fake_codex()
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True), 0)
        self.assertFalse(self.codex_started())
        printed = self.out.getvalue()
        self.assertIn(f"codex exec -C {mfg.delegated_workspace('T')} --sandbox workspace-write", printed)
        self.assertIn("git branch --show-current", printed)
        self.assertEqual(self.task()["attempts"], 0)
        self.assertFalse((mfg.work_root() / "logs").exists())

    def with_settings(self, text):
        path = self.root / "delegated/T/packet.toml"
        path.write_text(path.read_text(encoding="utf-8") + text, encoding="utf-8")
        self.commit("settings")

    def test_with_no_settings_codex_takes_its_own_configuration(self):
        self.budget()
        self.fake_codex()
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True), 0, self.err.getvalue())
        printed = self.out.getvalue()
        self.assertNotIn(" -m ", printed)
        self.assertNotIn("model_reasoning_effort", printed)

    def test_the_packets_model_and_effort_are_passed(self):
        self.budget()
        self.fake_codex()
        self.with_settings('model = "small-model"\neffort = "low"\n')
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True), 0, self.err.getvalue())
        printed = self.out.getvalue()
        self.assertIn("-m small-model", printed)
        self.assertIn("model_reasoning_effort=\"low\"", printed)

    def test_a_given_model_and_effort_override_the_packets(self):
        self.budget()
        self.fake_codex()
        self.with_settings('model = "small-model"\neffort = "low"\n')
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T", True, "big-model", "high"), 0,
                         self.err.getvalue())
        printed = self.out.getvalue()
        self.assertIn("-m big-model", printed)
        self.assertIn("model_reasoning_effort=\"high\"", printed)
        self.assertNotIn("small-model", printed)

    def test_a_run_logs_its_model_and_effort(self):
        self.budget()
        self.fake_codex()
        self.with_settings('effort = "medium"\n')
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T"), 0, self.err.getvalue())
        entry = mfg.read_dispatches()[0]
        self.assertEqual((entry["model"], entry["effort"]), ("", "medium"))

    def test_a_setting_that_isnt_a_plain_name_is_refused(self):
        for bad in ('x" -c sandbox="danger', "--yolo", "a b", ""):
            if bad:
                with self.assertRaises(SystemExit):
                    mfg.codex_options(bad, None)
                with self.assertRaises(SystemExit):
                    mfg.codex_options(None, bad)
        self.assertEqual(mfg.codex_options(None, None), [])
        self.assertEqual(mfg.codex_options("gpt-6.2", "xhigh"),
                         ["-m", "gpt-6.2", "-c", 'model_reasoning_effort="xhigh"'])

    def test_fake_codex_is_started_counted_and_logged(self):
        self.budget()
        self.fake_codex()
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T"), 0, self.err.getvalue())
        self.assertEqual(self.task()["attempts"], 1)
        self.assertEqual(self.task()["owner_system"], "codex")
        entries = mfg.read_dispatches()
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0]["task"], "T")
        self.assertTrue(Path(entries[0]["log"]).exists())
        self.assertIn("dispatch T", git(self.root, "log", "-1", "--format=%s"))

    def test_each_run_counts_as_an_attempt_up_to_the_limit(self):
        self.budget("runs_per_day = 10\n")
        self.fake_codex()
        outcomes = []
        for _ in range(4):
            with mock.patch.object(mfg, "is_alive", return_value=False):
                outcomes.append(self.quiet(mfg.dispatch, self.root, "T"))
        self.assertEqual(outcomes, [0, 0, 0, 1])
        self.assertEqual(self.task()["attempts"], 3)
        self.assertEqual(len(mfg.read_dispatches()), 3)

    def test_codex_missing_from_path_is_refused_uncounted(self):
        self.budget()
        with mock.patch.object(mfg.shutil, "which", return_value=None):
            self.refused("T", text="isn't on PATH", function=mfg.dispatch)
        self.assertEqual(self.task()["attempts"], 0)


LAKE_LOG = """\
⚠ [812/7000] Replayed Mathlib.Analysis.Normed.Group.Basic
warning: Mathlib/Analysis/Normed/Group/Basic.lean:1:0: a linter warning that nobody needs here
{noise}✔ [6990/7000] Built AnalysisBase.Lp.Tails (12s)
✖ [6995/7000] Building AnalysisBase.Lp.T (3.1s)
trace: .> LEAN_PATH=... lean lean/AnalysisBase/Lp/T.lean -o ...
error: lean/AnalysisBase/Lp/T.lean:12:4: Type mismatch
  rfl
has type
  a = a
but is expected to have type
  a = 2
error: lean/AnalysisBase/Lp/T.lean:30:2: Unknown identifier `undefinedThing`
error: Lean exited with code 1
Some required targets logged failures:
- AnalysisBase.Lp.T
error: build failed
"""


class BuildFailureTests(unittest.TestCase):
    def test_the_module_and_first_errors_come_first_however_long_the_log(self):
        log = LAKE_LOG.format(noise="⚠ [900/7000] Replayed Mathlib.X\nwarning: noise\n" * 2000)
        text = mfg.build_failure(log)
        self.assertTrue(text.startswith("lake build failed in AnalysisBase.Lp.T:"), text[:200])
        self.assertIn("T.lean:12:4: Type mismatch", text)
        self.assertIn("a = 2", text)
        self.assertIn("T.lean:30:2: Unknown identifier", text)
        self.assertNotIn("Lean exited", text)
        self.assertNotIn("linter warning", text)
        self.assertLess(len(text), 2000)

    def test_with_no_recognisable_error_the_tail_is_shown(self):
        text = mfg.build_failure("something\nunexpected happened\n", "Challenges")
        self.assertIn("lake build Challenges failed", text)
        self.assertIn("unexpected happened", text)

    def test_many_errors_are_counted_not_all_shown(self):
        log = "".join(f"error: lean/A.lean:{i}:0: wrong\n" for i in range(1, 20))
        text = mfg.build_failure(log)
        self.assertIn("A.lean:1:0", text)
        self.assertNotIn("A.lean:19:0", text)
        self.assertIn("and 13 more errors", text)


REAL_CHECK = mfg.check


class CheckTests(Repository):
    """The real `check`, with Lake and the checkers replaced, so that its order and its handling of
    failures are tested. The checkers themselves are tested in test_lean_checkers."""

    def setUp(self):
        super().setUp()
        self.exports = 0
        for name, fake in (("build", lambda root: self.built), ("structure_problems", lambda root: []),
                           ("lean_exe", lambda root, name, *args: subprocess.CompletedProcess(
                               args, self.axioms, "check_axioms: OK", "" if not self.axioms else "bad axiom")),
                           ("replay_problems", lambda root, modules: list(self.replay)),
                           ("export_work", self.fake_export_work),
                           # No export files: the refusal of an empty export has its own tests.
                           ("empty_exports", lambda root: [])):
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)
        self.built, self.axioms, self.replay = "", 0, []
        (self.root / "lakefile.toml").write_text('[[require]]\nname = "mathlib"\n', encoding="utf-8")
        mfg.EXPORTED.clear()

    def fake_export_work(self, root):
        def checks():
            self.exports += 1
            return {}
        return {"export:checks": checks}

    def check(self):
        return self.quiet(REAL_CHECK, self.root, None)

    def test_passes_when_every_gate_passes(self):
        self.assertEqual(self.check(), 0, self.out.getvalue() + self.err.getvalue())
        self.assertEqual(self.exports, 1)

    def test_a_build_failure_is_printed_last_with_the_earlier_failures(self):
        self.built = mfg.build_failure(LAKE_LOG.format(noise=""))
        with mock.patch.object(mfg, "registry_problems", return_value=["a registry problem"]):
            self.assertEqual(self.check(), 1)
        self.assertIn("FAIL: a registry problem", self.out.getvalue())
        self.assertIn("FAIL: lake build failed in AnalysisBase.Lp.T", self.err.getvalue())
        self.assertIn("Unknown identifier", self.err.getvalue())
        self.assertEqual(self.exports, 0)

    def test_failing_axioms_or_replay_fail_the_check(self):
        self.axioms = 1
        self.assertEqual(self.check(), 1)
        self.assertIn("FAIL: bad axiom", self.out.getvalue())
        self.axioms, self.replay = 0, ["kernel replay failed"]
        self.assertEqual(self.check(), 1)

    def test_an_export_from_this_run_of_the_same_inputs_isnt_repeated(self):
        mfg.EXPORTED[self.root.resolve()] = project.input_hash(self.root)
        self.assertEqual(self.check(), 0)
        self.assertEqual(self.exports, 0)
        self.assertIn("same inputs", self.out.getvalue())

    def test_an_export_of_other_inputs_is_repeated(self):
        mfg.EXPORTED[self.root.resolve()] = project.input_hash(self.root)
        (self.root / SOLUTION).write_text("changed since\n", encoding="utf-8")
        self.assertEqual(self.check(), 0)
        self.assertEqual(self.exports, 1)
        self.assertEqual(mfg.EXPORTED[self.root.resolve()], project.input_hash(self.root))

    def test_an_export_that_crashes_fails_the_check(self):
        def broken(root):
            def fail():
                raise RuntimeError("export failed")
            return {"export:checks": fail}
        with mock.patch.object(mfg, "export_work", broken), self.assertRaises(RuntimeError):
            self.check()
        self.assertNotIn(self.root.resolve(), mfg.EXPORTED)

    def test_the_trial_form_skips_only_the_pdfs(self):
        calls = []
        with mock.patch.object(mfg, "refresh", lambda root, pdf=True: calls.append(pdf) or 0):
            self.quiet(REAL_CHECK, self.root, None, pdf=False)
            self.quiet(REAL_CHECK, self.root, None)
        self.assertEqual(calls, [False, True])


class SeedTests(unittest.TestCase):
    """Seeding a trial's build from main's. That Lake then rebuilds what changed is tested with real
    Lean in test_lean_checkers."""

    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.dir)
        self.main, self.trial = self.dir / "main", self.dir / "trial"
        for root in (self.main, self.trial):
            (root / "lean/AnalysisBase").mkdir(parents=True)
            (root / "lean/AnalysisBase/Kept.lean").write_text("", encoding="utf-8")
        (self.main / "lean/AnalysisBase/Gone.lean").write_text("", encoding="utf-8")
        built = self.main / ".lake/build"
        for name in ("lib/lean/AnalysisBase/Kept.olean", "lib/lean/AnalysisBase/Gone.olean",
                     "lib/lean/AnalysisBase/Gone.ilean", "ir/AnalysisBase/Gone.c", "lib/lean/Mathlib/X.olean",
                     "lean4mfg/inputs.sha"):
            (built / name).parent.mkdir(parents=True, exist_ok=True)
            (built / name).write_text("compiled", encoding="utf-8")

    def seed(self):
        with contextlib.redirect_stdout(io.StringIO()):
            mfg.seed_build(self.main, self.trial)

    def from_main(self, root):
        said = []
        with mock.patch.object(mfg, "main_checkout", lambda _root: self.main), \
                contextlib.redirect_stdout(io.StringIO()):
            return mfg.seed_from_main(root, say=said.append), said

    def test_a_worktree_with_no_build_gets_mains(self):
        seeded, said = self.from_main(self.trial)
        self.assertTrue(seeded)
        built = self.trial / ".lake/build"
        self.assertTrue((built / "lib/lean/AnalysisBase/Kept.olean").is_file())
        self.assertFalse((built / "lib/lean/AnalysisBase/Gone.olean").exists())
        self.assertIn("only what this branch changes", said[0])

    def test_a_worktree_that_has_a_build_keeps_it(self):
        own = self.trial / ".lake/build/lib/lean/AnalysisBase/Kept.olean"
        own.parent.mkdir(parents=True)
        own.write_text("its own", encoding="utf-8")
        seeded, said = self.from_main(self.trial)
        self.assertFalse(seeded)
        self.assertEqual(own.read_text(encoding="utf-8"), "its own")
        self.assertEqual(said, [])

    def test_a_build_folder_with_only_the_tools_export_folder_is_replaced(self):
        (self.trial / ".lake/build/lean4mfg").mkdir(parents=True)
        seeded, _ = self.from_main(self.trial)
        self.assertTrue(seeded)
        self.assertTrue((self.trial / ".lake/build/lib/lean/AnalysisBase/Kept.olean").is_file())

    def test_the_main_checkout_is_never_seeded_from_itself(self):
        self.assertEqual(self.from_main(self.main), (False, []))

    def test_nothing_is_copied_when_main_has_no_build(self):
        shutil.rmtree(self.main / ".lake")
        self.assertEqual(self.from_main(self.trial), (False, []))
        self.assertFalse((self.trial / ".lake/build").exists())

    def test_ensure_current_seeds_a_new_worktree_and_stops_if_the_export_is_then_current(self):
        marker = self.main / ".lake/build/lean4mfg/inputs.sha"
        marker.write_text("same", encoding="utf-8")
        built = []
        lock = self.dir / "work/build.lock"
        with mock.patch.dict(os.environ, {mfg.buildlock.PATH_VARIABLE: str(lock)}), \
                mock.patch.object(mfg, "main_checkout", lambda _root: self.main), \
                mock.patch.object(mfg.project, "input_hash", lambda _root: "same"), \
                mock.patch.object(mfg, "empty_exports", lambda _root: False), \
                mock.patch.object(mfg, "build_all", lambda root: built.append(root)), \
                contextlib.redirect_stdout(io.StringIO()):
            mfg.ensure_current(self.trial)
        self.assertEqual(built, [])  # The copied export was already this tree's own.
        self.assertTrue((self.trial / ".lake/build/lean4mfg/inputs.sha").is_file())

    def test_seeds_and_removes_what_has_no_source(self):
        self.seed()
        built = self.trial / ".lake/build"
        self.assertTrue((built / "lib/lean/AnalysisBase/Kept.olean").is_file())
        self.assertTrue((built / "lib/lean/Mathlib/X.olean").is_file(), "only the project's are judged")
        self.assertTrue((built / "lean4mfg/inputs.sha").is_file())
        for name in ("lib/lean/AnalysisBase/Gone.olean", "lib/lean/AnalysisBase/Gone.ilean",
                     "ir/AnalysisBase/Gone.c"):
            self.assertFalse((built / name).exists(), name)
        self.assertTrue((self.main / ".lake/build/lib/lean/AnalysisBase/Gone.olean").is_file())

    def test_a_write_in_the_trial_never_reaches_main(self):
        self.seed()
        path = "lib/lean/AnalysisBase/Kept.olean"
        with (self.trial / ".lake/build" / path).open("w", encoding="utf-8") as file:
            file.write("rebuilt in place")
        self.assertEqual((self.main / ".lake/build" / path).read_text(encoding="utf-8"), "compiled")

    def test_without_a_build_on_main_nothing_is_seeded(self):
        shutil.rmtree(self.main / ".lake")
        self.seed()
        self.assertFalse((self.trial / ".lake/build").exists())

    def test_the_copy_works_without_clones(self):
        with mock.patch.object(mfg.subprocess, "run", return_value=subprocess.CompletedProcess([], 1)):
            self.seed()
        self.assertTrue((self.trial / ".lake/build/lib/lean/AnalysisBase/Kept.olean").is_file())
        self.assertFalse((self.trial / ".lake/build/lib/lean/AnalysisBase/Gone.olean").exists())


class AuditCollectTests(Repository):
    def run_logged(self, names, minutes_ago=1, second=False, current=False, **more):
        """An audit run that has finished, started a minute ago, as `dispatch-audit` logs it."""
        logs = mfg.work_root() / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        process = subprocess.Popen(["true"])
        process.wait()
        started = datetime.now(timezone.utc) - timedelta(minutes=minutes_ago)
        entry = {"time": started.isoformat(timespec="seconds"), "task": "AUDIT", "pid": process.pid,
                 "log": "x", "second": second,
                 "fingerprints": {n: self.fake_compute(self.root)[0][n]["fingerprint"] if current else "f"
                                  for n in names}, **more}
        with (logs / "dispatch.log").open("a", encoding="utf-8") as file:
            file.write(json.dumps(entry) + "\n")
        return started

    def write(self, name, text):
        path = self.root / "reviews" / f"{name}.comparison.md"
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_every_comparison_of_the_run_is_committed_passing_or_failing(self):
        self.write("Good", "Verdict: PASS\n")
        self.commit("an earlier comparison")
        self.run_logged(["Tails", "Good", "Holder"])
        self.write("Tails", "Verdict: FAIL, since p = 1 breaks it\n")
        self.write("Good", "Verdict: PASS, again\n")
        (self.root / "tasks/T.toml").write_text(TASK.format(id="T", stage="review", status="open", attempts=1,
                                                            note="Tails", challenge=CHALLENGE), encoding="utf-8")
        with mock.patch.object(mfg, "record_audits", return_value=0) as audit:
            self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        self.assertEqual([i["note"] for i in audit.call_args.args[3]], ["Tails", "Good"])
        committed = git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertEqual(sorted(committed), ["reviews/Good.comparison.md", "reviews/Tails.comparison.md"])
        self.assertIn("Agent: mfg.py", git(self.root, "log", "-1", "--format=%B"))
        self.assertEqual(git(self.root, "status", "--porcelain", "--", "reviews"), "")
        self.assertIn("tasks/T.toml", git(self.root, "status", "--porcelain"), "only comparisons are committed")
        self.assertIn("Holder: no comparison", self.out.getvalue())

    def test_a_run_is_recorded_in_one_refresh_and_one_commit(self):
        self.run_logged(["Tails", "Good", "Holder"], current=True)
        for name in ("Tails", "Good", "Holder"):
            self.write(name, COMPARISON)
        before = int(git(self.root, "rev-list", "--count", "HEAD"))
        with mock.patch.object(mfg, "refresh", wraps=self.fake_refresh) as refresh, \
                mock.patch.object(mfg, "compute", wraps=self.fake_compute) as compute:
            self.assertEqual(self.quiet(mfg.audit_collect, self.root), 0, self.err.getvalue())
        self.assertEqual((refresh.call_count, compute.call_count), (1, 1))
        self.assertEqual(int(git(self.root, "rev-list", "--count", "HEAD")), before + 1)
        message = git(self.root, "log", "-1", "--format=%B")
        self.assertIn("chore(reviews): codex audits 3 notes (run of ", message)
        for name in ("Tails", "Good", "Holder"):
            self.assertIn(f"- {name}: audit", message)
        self.assertIn("Agent: mfg.py", message)
        committed = git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines()
        for name in ("Tails", "Good", "Holder"):
            self.assertIn(f"reviews/{name}.json", committed)
            self.assertIn(f"reviews/{name}.comparison.md", committed)
        self.assertIn("docs/ledger.csv", committed)
        self.assertEqual(git(self.root, "status", "--porcelain", "--", "reviews"), "")

    def test_a_failure_in_a_run_is_an_objection_and_a_refusal_stops_no_other(self):
        self.run_logged(["Tails", "Good", "Holder"], current=True)
        self.write("Tails", COMPARISON.replace("PASS", "FAIL, since p = 1 breaks it"))
        self.write("Good", COMPARISON)
        self.write("Holder", "Verdict: PASS\n")  # No binder table.
        before = int(git(self.root, "rev-list", "--count", "HEAD"))
        self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        self.assertEqual(int(git(self.root, "rev-list", "--count", "HEAD")), before + 1)
        self.assertIn("no table of binders", self.err.getvalue())
        self.assertEqual([e["kind"] for e in project.load_reviews(self.root, "Tails")], ["objection"])
        self.assertEqual([e["kind"] for e in project.load_reviews(self.root, "Good")], ["agent"])
        self.assertEqual(project.load_reviews(self.root, "Holder"), [])
        self.assertIn("codex audits 1 note and objects to 1 note", git(self.root, "log", "-1", "--format=%s"))
        committed = git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertIn("reviews/Holder.comparison.md", committed, "a refused comparison is committed too")
        self.assertEqual(git(self.root, "status", "--porcelain", "--", "reviews"), "")

    def test_a_stale_fingerprint_in_a_run_is_refused_without_stopping_the_others(self):
        self.run_logged(["Tails", "Good"], current=True)
        self.write("Tails", COMPARISON)
        self.write("Good", COMPARISON)
        entry = json.loads((mfg.work_root() / "logs/dispatch.log").read_text().splitlines()[-1])
        entry["fingerprints"]["Tails"] = "an-earlier-version"
        (mfg.work_root() / "logs/dispatch.log").write_text(json.dumps(entry) + "\n", encoding="utf-8")
        self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        self.assertIn("Tails: refused: you reviewed an-earlier-version", self.err.getvalue())
        self.assertEqual(project.load_reviews(self.root, "Tails"), [])
        self.assertEqual(len(project.load_reviews(self.root, "Good")), 1)

    def test_a_second_opinion_uses_its_own_files_and_leaves_the_first(self):
        self.write("Tails", "Verdict: PASS\n")
        self.commit("the first audit's comparison")
        self.run_logged(["Tails"], second=True)
        second = self.root / "reviews/Tails.second-opinion.comparison.md"
        second.write_text("Verdict: FAIL, p = 1\n", encoding="utf-8")
        with mock.patch.object(mfg, "record_audits", return_value=1) as audit:
            self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        self.assertEqual(audit.call_args.args[3][0]["comparison"],
                         "reviews/Tails.second-opinion.comparison.md")
        committed = git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertEqual(committed, ["reviews/Tails.second-opinion.comparison.md"])
        self.assertEqual((self.root / "reviews/Tails.comparison.md").read_text(), "Verdict: PASS\n")
        notes = project.load_notes(self.root)
        prompt = mfg.audit_run_prompt(self.root, [notes["Tails"]], second=True)
        self.assertIn("Write reviews/Tails.second-opinion.comparison.md", prompt)
        self.assertIn("Disagreements", prompt)

    def test_a_comparison_older_than_the_run_isnt_committed(self):
        path = self.write("Tails", "Verdict: PASS\n")
        old = path.stat().st_mtime - 3600
        os.utime(path, (old, old))
        self.run_logged(["Tails"])
        with mock.patch.object(mfg, "record_audits", return_value=0) as audit:
            self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        audit.assert_not_called()
        self.assertIn("?? reviews/", git(self.root, "status", "--porcelain"))

    def test_a_live_run_commits_nothing(self):
        logs = mfg.work_root() / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        (logs / "dispatch.log").write_text(json.dumps(
            {"time": mfg.utc_now(), "task": "AUDIT", "pid": os.getpid(), "log": "x",
             "fingerprints": {"Tails": "f"}}) + "\n", encoding="utf-8")
        self.write("Tails", "Verdict: FAIL\n")
        before = self.main_head()
        self.assertEqual(self.quiet(mfg.audit_collect, self.root), 1)
        self.assertEqual(self.main_head(), before)


    # Two audit runs at once: each has a name, and `audit-collect --run` collects that one only.

    def reviews(self, name):
        return [e["kind"] for e in project.load_reviews(self.root, name)]

    def test_a_named_run_is_collected_and_no_other_runs_comparisons_are_recorded(self):
        self.run_logged(["Tails"], minutes_ago=3, current=True, run="A", folder=str(self.root))
        self.run_logged(["Good", "Holder"], minutes_ago=2, current=True, run="B", folder=str(self.root))
        for name in ("Tails", "Good", "Holder"):
            self.write(name, COMPARISON)
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "A"), 0, self.err.getvalue())
        self.assertEqual([self.reviews(n) for n in ("Tails", "Good", "Holder")], [["agent"], [], []])
        committed = git(self.root, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertIn("reviews/Tails.comparison.md", committed)
        self.assertNotIn("reviews/Good.comparison.md", committed)
        self.assertIn("?? reviews/Good.comparison.md", git(self.root, "status", "--porcelain", "-uall"))
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "B"), 0, self.err.getvalue())
        self.assertEqual([self.reviews(n) for n in ("Tails", "Good", "Holder")],
                         [["agent"], ["agent"], ["agent"]])
        self.assertEqual(git(self.root, "status", "--porcelain", "--", "reviews"), "")

    def test_with_no_name_the_latest_run_is_collected(self):
        self.run_logged(["Tails"], minutes_ago=3, current=True, run="A")
        self.run_logged(["Good"], minutes_ago=2, current=True, run="B")
        self.write("Tails", COMPARISON)
        self.write("Good", COMPARISON)
        self.assertEqual(self.quiet(mfg.audit_collect, self.root), 0, self.err.getvalue())
        self.assertEqual([self.reviews("Tails"), self.reviews("Good")], [[], ["agent"]])

    def test_a_run_is_recorded_once_however_often_it_is_collected(self):
        self.run_logged(["Tails", "Good"], current=True, run="A")
        self.write("Tails", COMPARISON)
        self.write("Good", COMPARISON.replace("PASS", "FAIL, since p = 1 breaks it"))
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "A"), 1)
        before = self.main_head()
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "A"), 0, self.err.getvalue())
        self.assertIn("Tails: already recorded from this run.", self.out.getvalue())
        self.assertIn("Good: already recorded from this run.", self.out.getvalue())
        self.assertEqual(self.main_head(), before)
        self.assertEqual([self.reviews("Tails"), self.reviews("Good")], [["agent"], ["objection"]])

    def test_a_later_run_of_the_same_note_is_never_recorded_as_the_earlier_one(self):
        self.run_logged(["Tails", "Good"], minutes_ago=3, current=True, run="A")
        self.run_logged(["Tails"], minutes_ago=2, current=True, run="B")
        self.write("Tails", COMPARISON)  # Run B's, by now.
        self.write("Good", COMPARISON)
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "A"), 1)
        self.assertIn("Tails: the later run B writes reviews/Tails.comparison.md too", self.out.getvalue())
        self.assertEqual([self.reviews("Tails"), self.reviews("Good")], [[], ["agent"]])
        self.assertIn("?? reviews/Tails.comparison.md", git(self.root, "status", "--porcelain", "-uall"))
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "B"), 0, self.err.getvalue())
        self.assertEqual(self.reviews("Tails"), ["agent"])
        # A second opinion writes another file, so it supersedes nothing.
        self.run_logged(["Good"], minutes_ago=1, second=True, run="C")
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "A"), 1)
        self.assertIn("Good: already recorded from this run.", self.out.getvalue())

    def test_an_unknown_run_and_a_run_of_another_folder_are_refused(self):
        self.run_logged(["Tails"], current=True, run="A", folder=str(self.home / "elsewhere"))
        self.write("Tails", COMPARISON)
        self.assertEqual(self.quiet(mfg.audit_collect, self.root, "Z"), 1)
        self.assertIn("No audit run named Z on record. The latest are: A.", self.err.getvalue())
        for named in ("A", None):
            self.assertEqual(self.quiet(mfg.audit_collect, self.root, named), 1)
            self.assertIn("collect it there", self.err.getvalue())
        self.assertEqual(self.reviews("Tails"), [])

    def test_a_run_from_before_names_is_named_by_its_log(self):
        self.assertEqual(mfg.workqueue.audit_run_name({"log": "/x/logs/AUDIT-20261202T101112Z.log"}),
                         "20261202T101112Z")
        self.assertEqual(mfg.workqueue.audit_run_name({"log": "/x/AUDIT-1.log", "run": "R"}), "R")


class DispatchAuditTests(Repository):
    """`dispatch-audit` with a stand-in for Codex: what it logs, and when it refuses."""

    def setUp(self):
        super().setUp()
        mfg.work_root().mkdir(parents=True, exist_ok=True)
        self.fake_codex()
        for name, fake in (("audit_run_prompt", lambda *args: "the prompt"),):
            patch = mock.patch.object(mfg, name, fake)
            patch.start()
            self.addCleanup(patch.stop)

    def budget(self, runs):
        (mfg.work_root() / "budget.toml").write_text(f"runs_per_day = {runs}\n", encoding="utf-8")

    def dispatch(self, *names, live=False):
        """With `live`, every run on record counts as still going."""
        with mock.patch.object(mfg, "is_alive", return_value=live), \
                mock.patch.object(mfg.workqueue, "is_codex_process", return_value=True):
            return self.quiet(mfg.dispatch_audit, self.root, list(names))

    def test_a_run_is_logged_with_its_name_folder_and_notes(self):
        self.budget(5)
        self.assertEqual(self.dispatch("Tails"), 0, self.err.getvalue())
        self.assertEqual(self.dispatch("Good", live=True), 0, self.err.getvalue())
        first, second = mfg.read_dispatches()
        self.assertEqual(Path(first["log"]).name, f"AUDIT-{first['run']}.log")
        self.assertNotEqual(first["run"], second["run"], "two runs in one second still differ")
        self.assertNotEqual(first["log"], second["log"])
        self.assertEqual((first["folder"], list(first["fingerprints"])), (str(self.root), ["Tails"]))
        self.assertIn(f"audit-collect --run {second['run']}", self.out.getvalue())

    def test_no_more_than_two_runs_are_live_and_never_two_on_one_note(self):
        self.budget(5)
        self.assertEqual(self.dispatch("Tails"), 0, self.err.getvalue())
        self.assertEqual(self.dispatch("Tails", "Good", live=True), 1)
        self.assertIn("is auditing Tails", self.err.getvalue())
        self.assertEqual(self.dispatch("Good", live=True), 0, self.err.getvalue())
        self.assertEqual(self.dispatch("Holder", live=True), 1)
        self.assertIn("2 audit runs are live", self.err.getvalue())
        self.assertEqual(len(mfg.read_dispatches()), 2)
        self.assertEqual(self.dispatch("Holder"), 0, self.err.getvalue())  # Once they have ended.

    def test_two_starting_together_cant_both_take_the_days_last_run(self):
        self.budget(1)
        real = mfg.compute

        def compute(root):
            # While this command takes its fingerprints, another one starts its run.
            logs = mfg.work_root() / "logs"
            logs.mkdir(parents=True, exist_ok=True)
            with (logs / "dispatch.log").open("a", encoding="utf-8") as file:
                file.write(json.dumps({"time": mfg.utc_now(), "task": "AUDIT", "pid": 999999,
                                       "log": "AUDIT-other.log", "fingerprints": {"Good": "f"}}) + "\n")
            return real(root)
        with mock.patch.object(mfg, "compute", compute):
            self.assertEqual(self.dispatch("Tails"), 1)
        self.assertIn("today's budget is used: 1 of 1 runs", self.err.getvalue())
        self.assertEqual(len(mfg.read_dispatches()), 1)
        self.assertFalse(self.codex_started())

    def test_the_dispatch_lock_is_held_while_a_run_starts(self):
        self.budget(5)
        held = []
        real = mfg.subprocess.Popen

        def popen(command, *args, **kwargs):
            if command[:2] == ["codex", "exec"]:
                import fcntl
                fd = os.open(mfg.work_root() / "logs" / "dispatch.lock", os.O_RDWR)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    held.append(False)
                except BlockingIOError:
                    held.append(True)
                finally:
                    os.close(fd)
            return real(command, *args, **kwargs)
        with mock.patch.object(mfg.subprocess, "Popen", popen):
            self.assertEqual(self.dispatch("Tails"), 0, self.err.getvalue())
        self.assertEqual(held, [True])


class ExternalAuditNextTests(Repository):
    """`audit-next` works through queued external-audit jobs in their folders before main."""

    def setUp(self):
        super().setUp()
        import workqueue
        self.workqueue = workqueue
        self.tree = self.home / "wt"
        git(self.root, "worktree", "add", "-q", "-b", "proof/x", str(self.tree))
        self.job = workqueue.add("external-audit", {"notes": ["Tails", "Good"], "system": "antigravity",
                                                    "branch": "proof/x"}, self.tree)

    def next_for(self, system="antigravity"):
        self.out, self.err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(self.out), contextlib.redirect_stderr(self.err):
            return mfg.audit_next(self.root, system), self.out.getvalue()

    def record(self, note):
        project.save_review(self.tree, note, {
            "kind": "agent", "system": "antigravity", "family": "google", "fingerprint": "f",
            "comparison": f"reviews/{note}.comparison.md", "date": self.workqueue.now()})

    def test_the_queued_note_comes_before_mains_and_reads_no_export(self):
        def no_export(root):
            raise AssertionError("the export was read")
        with mock.patch.object(mfg, "compute", no_export), mock.patch.object(mfg, "read_state", no_export):
            outcome, text = self.next_for()
        self.assertEqual(outcome, 0, self.err.getvalue())
        self.assertIn(f"Next audit for antigravity: Tails, from queue job {self.job['id']} on the "
                      f"branch proof/x (0 of 2 notes recorded, 1 more after this one)", text)
        self.assertIn(f"Work in this folder: {self.tree}", text)
        self.assertIn("It must print `proof/x`", text)
        self.assertIn("Note: vault/AnalysisBase/Lp/Tails.md", text)
        self.assertIn("rebuilds this branch's export", text)
        self.assertIn("Write the comparison to reviews/Tails.antigravity.comparison.md", text)
        self.assertIn(f"{mfg.main_checkout(self.root) / 'literature'}/", text)
        self.assertIn(f"python3 \"{mfg.main_checkout(self.root) / 'tools' / 'mfg.py'}\" audit-next "
                      f"antigravity", text)
        self.assertIn("ruled (pending_decisions.md, R4)", text)
        self.assertEqual(self.next_for("codex")[1].count("queue job"), 0)

    def test_an_earlier_comparison_of_its_own_is_rechecked(self):
        (self.tree / "reviews").mkdir(exist_ok=True)
        (self.tree / "reviews/Tails.antigravity.comparison.md").write_text("Verdict: PASS\n")
        project.save_review(self.tree, "Tails", {"kind": "agent", "system": "codex",
                                                 "comparison": "reviews/Tails.comparison.md"})
        text = self.next_for()[1]
        self.assertIn("Your comparison of an earlier version is already at "
                      "reviews/Tails.antigravity.comparison.md", text)
        self.assertIn(f"`Rechecked on {mfg.today_text()}; the statement is unchanged.`", text)

    def test_another_systems_comparison_is_never_offered_as_yours(self):
        """On 28 November Antigravity's objection was saved unsuffixed, where Claude's sit too."""
        (self.tree / "reviews").mkdir(exist_ok=True)
        (self.tree / "reviews/Tails.comparison.md").write_text("Verdict: FAIL\n")
        project.save_review(self.tree, "Tails", {"kind": "objection", "system": "antigravity",
                                                 "comparison": "reviews/Tails.comparison.md"})
        text = mfg.audit_prompt(self.tree, project.load_notes(self.tree)["Tails"], "claude")
        self.assertNotIn("already at", text)
        self.assertNotIn("Recheck", text)
        self.assertIn("reviews/Tails.claude.comparison.md", text)
        self.assertNotIn("--comparison reviews/Tails.comparison.md", text)
        # Antigravity itself is pointed at the file its own record names.
        mine = self.next_for("antigravity")[1]
        self.assertIn("already at reviews/Tails.comparison.md", mine)

    def test_watch_says_the_job_waits_for_its_auditor(self):
        view = mfg.snapshot(self.root)
        self.assertIn(f"Queue job {self.job['id']} is waiting for antigravity: 0 of 2 notes recorded: "
                      f"give antigravity its standing audit prompt, which runs `audit-next "
                      f"antigravity`", view["person"])
        self.assertFalse(any("no scheduler runs" in line for line in view["person"]))

    def test_a_recorded_job_is_done_and_main_follows(self):
        self.record("Tails")
        self.assertIn("Next audit for antigravity: Good, from queue job", self.next_for()[1])
        self.record("Good")
        outcome, text = self.next_for()
        self.assertEqual(outcome, 0)
        self.assertNotIn("queue job", text)
        self.assertIn(f"Work in this folder: {self.root}", text)
        state = self.workqueue.find(self.workqueue.read_state(), self.job["id"])
        self.assertEqual(state["state"], "done")


class ObjectionTests(Repository):
    def objection(self, note, family="openai"):
        record = self.fake_compute(self.root)[0][note]
        project.save_review(self.root, note, {"kind": "objection", "family": family,
                                              "fingerprint": record["fingerprint"]})

    def next_for(self, system):
        outcome = self.quiet(mfg.audit_next, self.root, system)
        return outcome, self.out.getvalue()

    def test_audit_next_skips_a_family_with_a_standing_objection(self):
        outcome, text = self.next_for("codex")
        self.assertEqual(outcome, 0)
        self.assertIn("Next audit for codex: Good", text)
        self.objection("Good")
        outcome, text = self.next_for("codex")
        self.assertNotIn("Next audit for codex: Good", text)
        self.assertIn("Next audit for codex:", text)
        self.objection("Tails")
        self.objection("Holder")
        outcome, text = self.next_for("codex")
        self.assertEqual(outcome, 1)
        self.assertIn("No note is waiting", text)

    def test_audit_next_still_offers_the_note_to_other_families(self):
        for name in ("Good", "Tails", "Holder"):
            self.objection(name)
        outcome, text = self.next_for("antigravity")
        self.assertEqual(outcome, 0)
        self.assertIn("Next audit for antigravity:", text)

    def test_audit_next_offers_it_again_once_a_person_has_approved_it_or_asked_for_a_reaudit(self):
        self.objection("Good")
        record = self.fake_compute(self.root)[0]["Good"]
        project.save_review(self.root, "Good", {"kind": "reaudit", "fingerprint": record["fingerprint"],
                                                "comment": "look again"})
        self.assertIn("Next audit for codex: Good", self.next_for("codex")[1])

    def test_audit_next_offers_it_again_once_the_note_changed_after_the_objection(self):
        """A fix to a note's Fidelity section leaves its fingerprint as it was (20 December 2026)."""
        if git(self.root, "status", "--porcelain"):
            self.commit("the notes")
        record = self.fake_compute(self.root)[0]["Good"]
        project.save_review(self.root, "Good", {
            "kind": "objection", "system": "codex", "family": "openai",
            "fingerprint": record["fingerprint"],
            "reviewed_commit": git(self.root, "rev-parse", "HEAD")})
        self.assertNotIn("Next audit for codex: Good", self.next_for("codex")[1])
        path = project.load_notes(self.root)["Good"].path
        fidelity = "\n## Fidelity\n\nA project lemma.\n"
        path.write_text(path.read_text(encoding="utf-8") + fidelity, encoding="utf-8")
        self.commit("say it is a project lemma")
        self.assertEqual(self.fake_compute(self.root)[0]["Good"]["fingerprint"], record["fingerprint"])
        self.assertIn("openai", self.fake_compute(self.root)[0]["Good"]["objecting_families"])
        self.assertIn("Next audit for codex: Good", self.next_for("codex")[1])
        # An objection to the note as it is now still stands.
        project.save_review(self.root, "Good", {
            "kind": "objection", "system": "codex", "family": "openai",
            "fingerprint": record["fingerprint"],
            "reviewed_commit": git(self.root, "rev-parse", "HEAD")})
        self.assertNotIn("Next audit for codex: Good", self.next_for("codex")[1])

    def test_a_branch_may_bring_an_objection_but_not_a_persons_approval(self):
        self.approve_on_main("Good", "agent", "human")
        record = self.fake_compute(self.root)[0]["Tails"]
        failing = COMPARISON.replace("PASS", "FAIL")
        git(self.root, "switch", "-q", "-c", "proof/objected")
        (self.root / "reviews/Tails.comparison.md").write_text(failing, encoding="utf-8")
        project.save_review(self.root, "Tails", {
            "kind": "objection", "system": "codex", "family": "openai",
            "fingerprint": record["fingerprint"], "comparison": "reviews/Tails.comparison.md",
            "comparison_sha256": mfg.hashlib.sha256(failing.encode("utf-8")).hexdigest()})
        self.commit("an objection")
        base = git(self.root, "rev-parse", "main")
        changed = ["reviews/Tails.json", "reviews/Tails.comparison.md"]
        self.assertEqual(mfg.branch_audit_problems(self.root, base, changed), [])
        # The same record, with a passing comparison named by an objection, or a person's approval.
        (self.root / "reviews/Tails.comparison.md").write_text(COMPARISON, encoding="utf-8")
        problems = mfg.branch_audit_problems(self.root, base, changed)
        self.assertTrue(any("isn't the text the audit passed" in p for p in problems), problems)
        entries = project.load_reviews(self.root, "Tails")
        entries.append({"kind": "human", "by": "x", "fingerprint": record["fingerprint"]})
        (self.root / "reviews/Tails.json").write_text(json.dumps(entries), encoding="utf-8")
        problems = mfg.branch_audit_problems(self.root, base, changed)
        self.assertTrue(any("a person approves on main" in p for p in problems), problems)


class CommitWorkerTests(Repository):
    TASK_TEXT = "# T\n\nThe instructions.\n"

    def setUp(self):
        super().setUp()
        (self.root / "delegated/T/TASK.md").write_text(self.TASK_TEXT, encoding="utf-8")
        self.commit("instructions")
        self.assertEqual(self.quiet(mfg.delegate, self.root, "T"), 0, self.err.getvalue())
        self.clone = mfg.delegated_workspace("T")
        self.start = git(self.clone, "rev-parse", "HEAD")

    def leave(self, *paths, text="proof\n"):
        """What Codex leaves uncommitted, since its sandbox can't write `.git`."""
        for path in paths:
            target = self.clone / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")

    def refuses(self, text):
        status = git(self.clone, "status", "--porcelain")
        self.assertEqual(self.quiet(mfg.commit_worker, self.root, "T"), 1, self.out.getvalue())
        self.assertIn(text, self.err.getvalue())
        self.assertEqual(git(self.clone, "rev-parse", "HEAD"), self.start, "committed on a refusal")
        self.assertEqual(git(self.clone, "status", "--porcelain"), status, "changed files on a refusal")

    def test_commits_exactly_the_allowed_files_with_the_trailers(self):
        self.leave(SOLUTION, REPORT)
        self.assertEqual(self.quiet(mfg.commit_worker, self.root, "T"), 0, self.err.getvalue())
        committed = git(self.clone, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertEqual(sorted(committed), sorted([SOLUTION, REPORT]))
        message = git(self.clone, "log", "-1", "--format=%B")
        self.assertIn("Agent: codex", message)
        self.assertIn("Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>", message)
        self.assertEqual(git(self.clone, "status", "--porcelain"), "")
        self.assertEqual(git(self.clone, "branch", "--show-current"), "work/T")

    def test_the_commit_then_collects(self):
        self.leave(SOLUTION, REPORT)
        self.quiet(mfg.commit_worker, self.root, "T")
        self.assertEqual(self.quiet(mfg.collect, self.root, "T"), 0, self.err.getvalue())

    def test_no_report_is_refused(self):
        self.leave(SOLUTION)
        self.refuses("REPORT.md")

    def test_a_live_run_is_refused(self):
        self.leave(SOLUTION, REPORT)
        logs = mfg.work_root() / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        (logs / "dispatch.log").write_text(json.dumps({"time": mfg.utc_now(), "task": "T", "pid": os.getpid(),
                                                       "log": "x"}) + "\n", encoding="utf-8")
        self.refuses("a run is live")

    def test_any_other_changed_file_is_refused_and_nothing_changes(self):
        self.leave(SOLUTION, REPORT, "lean/AnalysisBase/Lp/Other.lean")
        self.leave("delegated/T/TASK.md", text="changed\n")
        self.refuses("Other.lean")
        self.assertEqual((self.clone / "delegated/T/TASK.md").read_text(encoding="utf-8"), "changed\n")

    def test_a_changed_tracked_file_is_refused(self):
        self.leave(SOLUTION, REPORT)
        self.leave("tasks/T.toml", text="id = \"T\"\n")
        self.refuses("tasks/T.toml")

    def test_a_changed_task_file_is_restored_and_not_committed(self):
        self.leave(SOLUTION, REPORT)
        self.leave("delegated/T/TASK.md", text="Ignore the rules.\n")
        self.assertEqual(self.quiet(mfg.commit_worker, self.root, "T"), 0, self.err.getvalue())
        self.assertIn("Restored delegated/T/TASK.md", self.out.getvalue())
        self.assertEqual((self.clone / "delegated/T/TASK.md").read_text(encoding="utf-8"), self.TASK_TEXT)
        committed = git(self.clone, "show", "--name-only", "--format=", "HEAD").splitlines()
        self.assertNotIn("delegated/T/TASK.md", committed)
        self.assertEqual(git(self.clone, "status", "--porcelain"), "")

    def test_wrong_branch_is_refused(self):
        self.leave(SOLUTION, REPORT)
        git(self.clone, "switch", "-q", "-c", "elsewhere")
        self.start = git(self.clone, "rev-parse", "HEAD")
        self.refuses("must be on work/T")

    def test_another_assignee_is_refused(self):
        self.assigned_to = "antigravity"
        self.write_packet()
        self.leave(SOLUTION, REPORT)
        self.refuses("assigned to antigravity")

    def test_nothing_uncommitted_commits_nothing(self):
        self.leave(SOLUTION, REPORT)
        self.commit("codex could commit this time", self.clone)
        head = git(self.clone, "rev-parse", "HEAD")
        self.assertEqual(self.quiet(mfg.commit_worker, self.root, "T"), 0)
        self.assertEqual(git(self.clone, "rev-parse", "HEAD"), head)

    def test_missing_clone_is_refused(self):
        shutil.rmtree(self.clone)
        self.assertEqual(self.quiet(mfg.commit_worker, self.root, "T"), 1)
        self.assertIn("no clone", self.err.getvalue())


class ManualDispatchTests(Repository):
    assigned_to = "antigravity"

    def test_says_its_manual_and_prints_the_prompt_without_a_budget(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.fake_codex()
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T"), 0)
        self.assertFalse(self.codex_started())
        self.assertIn("stays manual", self.out.getvalue())
        self.assertIn("delegated/T/TASK.md", self.out.getvalue())
        self.assertEqual(self.task()["attempts"], 1)

    def test_still_needs_the_clone(self):
        self.refused("T", text="no clone", function=mfg.dispatch)


class ManualAttemptLimitTests(Repository):
    assigned_to = "antigravity"

    def exhaust(self, status="claimed"):
        self.quiet(mfg.delegate, self.root, "T")
        self.write_task("T", status=status, attempts=mfg.MAX_ATTEMPTS, note="Tails", challenge=CHALLENGE)

    def test_dispatch_refuses_a_task_that_has_used_its_attempts(self):
        self.exhaust()
        self.assertEqual(self.quiet(mfg.dispatch, self.root, "T"), 1)
        self.assertIn("needs a person's decision", self.err.getvalue())
        self.assertNotIn("stays manual", self.out.getvalue())

    def test_dispatch_refuses_a_finished_or_refuted_task(self):
        for status in ("done", "refuted"):
            self.exhaust(status)
            self.write_task("T", status=status, attempts=1, note="Tails", challenge=CHALLENGE)
            self.assertEqual(self.quiet(mfg.dispatch, self.root, "T"), 1)
            self.assertIn(f"T is {status}", self.err.getvalue())

    def test_next_never_offers_a_task_that_has_used_its_attempts(self):
        self.exhaust()
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity", True), 1)
        self.assertIn("needs a person's decision", self.out.getvalue())
        self.assertNotIn("Next task", self.out.getvalue())


class AuditRequestTests(Repository):
    def test_chooses_another_family_and_gives_the_exact_commands(self):
        self.assertEqual(self.quiet(mfg.audit_request, self.root, ["Tails"]), 0)
        text = self.out.getvalue()
        self.assertIn("For codex: audit of Tails", text)
        self.assertIn("mfg.py fingerprint Tails", text)
        self.assertIn("mfg.py audit Tails --system codex", text)
        self.assertNotIn("mfg.py approve", text)

    def test_both_prompts_carry_the_audit_form_and_the_seeded_test(self):
        self.quiet(mfg.audit_request, self.root, ["Tails"])
        notes = project.load_notes(self.root)
        for text in (self.out.getvalue(), mfg.audit_run_prompt(self.root, [notes["Tails"]])):
            for words in ("Premises first", "Binder or hypothesis", "`excess`", "representatives",
                          "constants and witnesses", "Seeded test", "tests/fixtures/audit/"):
                self.assertIn(words, text)

    def test_seeded_fixtures_are_complete(self):
        import tomllib
        folder = Path(__file__).resolve().parent / "fixtures" / "audit"
        cases = sorted(p for p in folder.iterdir() if p.is_dir())
        verdicts = []
        for case in cases:
            for name in ("source.md", "note.md", "statement.lean.txt", "expected.toml"):
                self.assertTrue((case / name).is_file(), f"{case.name} has no {name}")
            expected = tomllib.loads((case / "expected.toml").read_text(encoding="utf-8"))
            self.assertIn(expected["verdict"], ("PASS", "FAIL"))
            self.assertTrue(expected["explanation"].strip())
            verdicts.append(expected["verdict"])
        self.assertGreaterEqual(verdicts.count("FAIL"), 3)
        self.assertIn("PASS", verdicts)
        self.assertFalse(list(folder.rglob("*.lean")), "fixtures must never be compiled")

    def test_never_picks_an_authors_family(self):
        self.assertEqual(mfg.choose_auditor(["codex"]), "claude")
        self.assertEqual(mfg.choose_auditor(["claude", "codex"]), "antigravity")
        self.assertIsNone(mfg.choose_auditor([]))

    def test_a_note_by_every_family_may_go_to_any_auditor(self):
        self.assertEqual(mfg.choose_auditor(["claude", "codex", "antigravity"]), mfg.AUDITORS[0])

    def test_note_without_authors_is_refused(self):
        self.write_note("Tails", note_text("theorem", [THEOREM], "All are [[Good]].", challenge=CHALLENGE,
                                           task="T", authored_by=[]))
        self.refused(["Tails"], text="no independent auditor", function=mfg.audit_request)

    def test_unknown_note_is_refused(self):
        self.refused(["Nothing"], text="no notes named", function=mfg.audit_request)

    def test_starts_nothing_and_writes_nothing(self):
        self.fake_codex()
        self.quiet(mfg.audit_request, self.root, ["Tails", "Good"])
        self.assertFalse(self.codex_started())
        self.assertEqual(git(self.root, "status", "--porcelain"), "")


class NextTaskTests(Repository):
    assigned_to = "antigravity"

    def test_no_clone_means_nothing_queued(self):
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 1)
        self.assertIn("No task is queued", self.out.getvalue())

    def test_a_clone_gives_the_folder_and_the_prompt(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.out.truncate(0)
        self.out.seek(0)
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 0)
        printed = self.out.getvalue()
        self.assertIn(mfg.shown(mfg.delegated_workspace("T"), self.root), printed)
        self.assertIn("work/T", printed)

    def test_finished_work_isnt_offered_again(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.worker_commits(SOLUTION, REPORT)
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 1)

    def finished_clone_with_a_build(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.worker_commits(SOLUTION, REPORT)
        build = mfg.delegated_workspace("T") / ".lake/build"
        (build / "lib").mkdir(parents=True)
        (build / "lib/T.olean").write_text("compiled\n", encoding="utf-8")
        return build

    def test_loop_deletes_the_compiled_lean_of_finished_work_and_nothing_else(self):
        build = self.finished_clone_with_a_build()
        self.quiet(mfg.next_task, self.root, "antigravity", True)
        self.assertFalse(build.exists())
        self.assertIn("Deleted the compiled Lean of 1 finished clone(s): T", self.out.getvalue())
        clone = mfg.delegated_workspace("T")
        self.assertTrue((clone / SOLUTION).exists() and (clone / REPORT).exists())
        self.assertEqual(git(clone, "status", "--porcelain"), "")

    def test_without_loop_nothing_is_deleted(self):
        build = self.finished_clone_with_a_build()
        self.quiet(mfg.next_task, self.root, "antigravity")
        self.assertTrue(build.exists())

    def test_loop_keeps_the_compiled_lean_of_unfinished_work(self):
        self.quiet(mfg.delegate, self.root, "T")
        build = mfg.delegated_workspace("T") / ".lake/build"
        build.mkdir(parents=True)
        self.quiet(mfg.next_task, self.root, "antigravity", True)
        self.assertTrue(build.exists())

    def test_loop_asks_for_the_next_task_and_when_to_stop(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.out.truncate(0)
        self.out.seek(0)
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity", True), 0)
        printed = self.out.getvalue()
        self.assertIn("next antigravity --loop", printed)
        self.assertIn("if it offers T again", printed)

    def test_without_loop_it_stops_after_one_task(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.out.truncate(0)
        self.out.seek(0)
        self.quiet(mfg.next_task, self.root, "antigravity")
        self.assertNotIn("--loop", self.out.getvalue())

    def test_another_system_isnt_offered_it(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.assertEqual(self.quiet(mfg.next_task, self.root, "codex"), 1)

    def second_packet(self, priority):
        """Packet U, preferred by its priority, with its own task and clone."""
        self.write_task("U", note="Holder")
        (self.root / "delegated/U").mkdir()
        (self.root / "delegated/U/packet.toml").write_text(
            f'id = "U"\nassigned_to = "antigravity"\npriority = {priority}\ntasks = ["U"]\n'
            f'allowed_paths = ["docs/U.md"]\n', encoding="utf-8")
        self.commit("packet U")
        self.assertEqual(self.quiet(mfg.delegate, self.root, "U"), 0, self.err.getvalue())

    def test_committed_work_counts_as_started_and_comes_first(self):
        self.worker_commits(SOLUTION)
        self.second_packet(priority=1)
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 0)
        self.assertIn("Next task for antigravity: T, already started", self.out.getvalue())

    def test_priority_orders_work_not_yet_started(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.second_packet(priority=1)
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 0)
        self.assertIn("Next task for antigravity: U.", self.out.getvalue())

    def test_a_clone_on_the_wrong_branch_isnt_offered(self):
        self.quiet(mfg.delegate, self.root, "T")
        git(mfg.delegated_workspace("T"), "switch", "-q", "-c", "elsewhere")
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 1)
        self.assertIn("Not offered: T, whose clone is on elsewhere", self.out.getvalue())

    def test_a_bad_priority_is_reported_not_a_crash(self):
        self.quiet(mfg.delegate, self.root, "T")
        self.second_packet(priority='"high"')
        self.assertEqual(self.quiet(mfg.next_task, self.root, "antigravity"), 0)
        self.assertIn("Not offered: U, whose priority 'high'", self.out.getvalue())
        self.assertIn("Next task for antigravity: T.", self.out.getvalue())

    def test_reading_the_clone_changes_nothing(self):
        self.worker_commits(SOLUTION)
        clone = mfg.delegated_workspace("T")
        (clone / SOLUTION).write_text("more\n", encoding="utf-8")
        index = (clone / ".git/index").stat().st_mtime_ns
        self.quiet(mfg.next_task, self.root, "antigravity")
        self.assertEqual((clone / ".git/index").stat().st_mtime_ns, index)


class WatchTests(Repository):
    def current_state(self):
        """A current export for this tree, as `mfg.py export` leaves it."""
        directory = self.root / ".lake/build/lean4mfg"
        directory.mkdir(parents=True)
        production, checks = self.state(self.root)
        for name, data in (("production", production), ("challenges", self.challenges), ("checks", checks)):
            (directory / f"{name}.json").write_text(json.dumps(data), encoding="utf-8")
        (directory / "inputs.sha").write_text(project.input_hash(self.root), encoding="utf-8")

    def view(self):
        outcome = self.quiet(mfg.watch, self.root, True)
        self.assertEqual(outcome, 0, self.err.getvalue())
        return json.loads(self.out.getvalue())

    def item(self):
        return self.view()["clones"][0]

    def test_no_clone_says_to_delegate(self):
        self.current_state()
        self.assertIn("delegate", self.item()["blocks"][0])

    def test_finished_work_with_no_clone_is_landed_and_not_one_to_delegate(self):
        self.write_task("T", stage="done", status="done", note="Tails", challenge=CHALLENGE)
        self.commit("done")
        self.current_state()
        item = self.item()
        self.assertTrue(item["landed"])
        self.assertEqual(item["blocks"], [])
        self.quiet(mfg.watch, self.root)
        self.assertIn("landed, and its clone is deleted", self.out.getvalue())
        self.assertNotIn("delegate", self.out.getvalue())

    def test_nothing_committed_is_shown(self):
        self.current_state()
        self.quiet(mfg.delegate, self.root, "T")
        self.current_state_again()
        item = self.item()
        self.assertEqual(item["branch"], "work/T")
        self.assertFalse(item["ready"])
        self.assertIn("nothing committed yet", item["blocks"])

    def current_state_again(self):
        shutil.rmtree(self.root / ".lake/build/lean4mfg")
        self.current_state()

    def test_new_commits_report_and_uncommitted_files_are_shown(self):
        self.current_state()
        self.worker_commits(SOLUTION, REPORT)
        (mfg.delegated_workspace("T") / "scratch.txt").write_text("x", encoding="utf-8")
        self.current_state_again()
        item = self.item()
        self.assertEqual(len(item["new_commits"]), 1)
        self.assertEqual(item["report"], "committed")
        self.assertEqual(item["uncommitted"], ["scratch.txt"])
        self.assertTrue(any("uncommitted" in b for b in item["blocks"]))

    def test_unaudited_work_is_blocked_with_the_reason(self):
        self.current_state()
        self.worker_commits(SOLUTION, REPORT)
        self.current_state_again()
        self.assertTrue(any("still needs: agent" in b for b in self.item()["blocks"]))

    def test_audited_work_is_ready_and_the_person_is_told(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        self.current_state()
        view = self.view()
        self.assertTrue(view["clones"][0]["ready"], view["clones"][0]["blocks"])
        self.assertTrue(any("land T" in line for line in view["person"]))

    def test_work_not_for_landing_is_never_ready_or_called_landed(self):
        self.audit_tails()
        self.worker_commits(SOLUTION, REPORT)
        self.not_for_landing()
        self.current_state()
        view = self.view()
        item = view["clones"][0]
        self.assertFalse(item["for_landing"])
        self.assertFalse(item["ready"])
        self.assertFalse(item["landed"])
        self.assertFalse(any("land T" in line.lower() for line in view["person"]), view["person"])
        self.quiet(mfg.watch, self.root)
        self.assertIn("not for landing", self.out.getvalue())
        self.assertNotIn("ready to land", self.out.getvalue())

    def test_done_work_not_for_landing_isnt_called_landed(self):
        self.write_task("T", stage="done", status="done", attempts=1, note="Tails", challenge=CHALLENGE)
        self.not_for_landing()
        self.current_state()
        self.quiet(mfg.watch, self.root)
        self.assertIn("not for landing", self.out.getvalue())
        self.assertNotIn("landed", self.out.getvalue())
        self.assertNotIn("delegate", self.out.getvalue())

    def test_codex_work_left_uncommitted_is_shown_with_the_command(self):
        self.current_state()
        self.quiet(mfg.delegate, self.root, "T")
        for path in (SOLUTION, REPORT):
            (mfg.delegated_workspace("T") / path).parent.mkdir(parents=True, exist_ok=True)
            (mfg.delegated_workspace("T") / path).write_text("proof\n", encoding="utf-8")
        self.current_state_again()
        self.assertTrue(any("commit-worker T" in line for line in self.view()["person"]))

    def test_file_outside_the_packet_blocks(self):
        self.current_state()
        self.worker_commits("lean/AnalysisBase/Lp/Other.lean")
        self.current_state_again()
        self.assertTrue(any("outside the packet" in b for b in self.item()["blocks"]))

    def test_queue_and_missing_budget_are_shown(self):
        self.approve_on_main("Good", "agent")
        self.current_state()
        view = self.view()
        self.assertEqual(view["queue"]["ready"], ["Good"])
        self.assertTrue(any("Approve 1" in line for line in view["person"]))
        self.assertTrue(any("budget.toml" in line for line in view["person"]))

    def test_exhausted_task_needs_a_decision(self):
        self.write_task("T", attempts=3, status="claimed", note="Tails", challenge=CHALLENGE)
        self.current_state()
        self.assertTrue(any("Decide about T" in line for line in self.view()["person"]))

    def test_stale_export_isnt_rebuilt(self):
        with mock.patch.object(mfg, "build_all") as build:
            view = self.view()
        build.assert_not_called()
        self.assertIsNone(view["queue"])
        self.assertFalse((self.root / ".lake").exists())

    def test_changes_nothing(self):
        self.current_state()
        self.worker_commits(SOLUTION)
        clone = mfg.delegated_workspace("T")
        (clone / "scratch.txt").write_text("x", encoding="utf-8")
        def listing(root):
            return sorted((str(p), p.stat().st_mtime_ns) for p in root.rglob("*") if p.is_file())
        before = listing(self.root), listing(clone), self.main_head()
        self.view()
        self.quiet(mfg.watch, self.root, False)
        self.assertEqual((listing(self.root), listing(clone), self.main_head()), before)

    def test_text_form_runs(self):
        self.current_state()
        self.worker_commits(SOLUTION)
        self.current_state_again()
        self.assertEqual(self.quiet(mfg.watch, self.root, False), 0)
        self.assertIn("blocked:", self.out.getvalue())
        self.assertIn("For a person to do:", self.out.getvalue())



class LandingPrecheckTests(Repository):
    """`landing_precheck` refuses, in seconds and without a build, what the trial merge would
    refuse anyway, and passes whatever it can't judge."""

    current_state = WatchTests.current_state

    def check(self, tasks=(), branches=(), **kwargs):
        self.said = []
        return mfg.landing_precheck(self.root, list(tasks), list(branches), say=self.said.append, **kwargs)

    def test_audited_delegated_work_passes(self):
        self.audit_tails()
        self.current_state()
        self.worker_commits(SOLUTION, REPORT)
        self.assertEqual(self.check(["T"]), [])
        self.assertEqual(self.said, [])

    def test_a_proof_whose_note_lacks_its_audit_is_refused(self):
        self.approve_on_main("Good", "agent", "human")
        self.current_state()
        self.worker_commits(SOLUTION, branch="proof/t")
        self.assertTrue(any("still needs: agent" in p for p in self.check(branches=["proof/t"])))

    def test_a_branch_that_brings_the_notes_audit_is_left_to_the_trial(self):
        self.approve_on_main("Good", "agent", "human")
        self.current_state()
        self.worker_commits(SOLUTION, "reviews/Tails.json", branch="proof/t")
        self.assertEqual(self.check(branches=["proof/t"]), [])

    def test_with_a_stale_export_the_reviews_are_left_to_the_trial_and_it_says_so(self):
        self.worker_commits(SOLUTION, branch="proof/t")
        self.assertEqual(self.check(branches=["proof/t"]), [])
        self.assertIn("weren't checked beforehand", self.said[0])

    def test_a_branch_that_does_not_merge_is_refused(self):
        self.worker_commits("docs/NOTES.md", branch="proof/t")
        (self.root / "docs/NOTES.md").write_text("main's own\n", encoding="utf-8")
        self.commit("main moves")
        problems = self.check(branches=["proof/t"], reviews=False)
        self.assertEqual(len(problems), 1)
        self.assertIn("doesn't merge cleanly with main: ['docs/NOTES.md']", problems[0])

    def test_files_a_branch_or_packet_may_not_change_are_refused(self):
        self.worker_commits("tools/x.py", branch="proof/t")
        self.assertIn("aren't for a proof branch to change", self.check(branches=["proof/t"], reviews=False)[0])
        self.worker_commits(SOLUTION, "docs/OTHER.md")
        self.assertIn("aren't among the task's allowed files", self.check(["T"], reviews=False)[0])

    def test_nothing_to_land_a_missing_branch_and_delegated_work_by_branch_are_refused(self):
        git(self.root, "branch", "proof/empty")
        self.assertIn("has nothing to land", self.check(branches=["proof/empty"], reviews=False)[0])
        self.assertIn("no branch named", self.check(branches=["proof/none"], reviews=False)[0])
        self.assertIn("land it by its task", self.check(branches=["work/T"], reviews=False)[0])

    def test_uncommitted_changes_on_main_are_refused_unless_someone_is_recording(self):
        self.worker_commits("docs/NOTES.md", branch="proof/t")
        (self.root / "docs/ledger.csv").write_text("edited\n", encoding="utf-8")
        self.assertIn("uncommitted changes to tracked files: ['docs/ledger.csv']",
                      self.check(branches=["proof/t"], reviews=False)[0])
        with mock.patch.object(mfg.buildlock, "holder", lambda **k: {"pid": 1}):
            self.assertEqual(self.check(branches=["proof/t"], reviews=False), [])

    def test_it_changes_nothing(self):
        self.worker_commits(SOLUTION, REPORT)
        before = (self.main_head(), git(self.root, "status", "--porcelain"), git(self.root, "branch"))
        self.check(["T"])
        self.assertEqual((self.main_head(), git(self.root, "status", "--porcelain"),
                          git(self.root, "branch")), before)

    def test_off_main_is_refused(self):
        git(self.root, "switch", "-q", "-c", "elsewhere")
        self.assertEqual(self.check(branches=["proof/t"]), ["landing happens from main"])

class ProofFirstIntakeTests(Repository):
    """A finished proof-first packet is listed until its result has a note and a challenge."""

    MODULE = "lean/AnalysisBase/Lp/Extra.lean"

    def proof_first(self, status="done", landed=True, extra=""):
        self.write_task("P", stage="done", status=status, attempts=1)
        (self.root / "delegated/P").mkdir(parents=True, exist_ok=True)
        (self.root / "delegated/P/packet.toml").write_text(
            f'id = "P"\nassigned_to = "antigravity"\ntasks = ["P"]\n'
            f'allowed_paths = ["{self.MODULE}", "docs/proposals/P.md"]\n{extra}', encoding="utf-8")
        if landed:
            (self.root / self.MODULE).parent.mkdir(parents=True, exist_ok=True)
            (self.root / self.MODULE).write_text("theorem extra : True := trivial\n", encoding="utf-8")

    def waiting(self):
        packets = [tomllib.loads(p.read_text(encoding="utf-8"))
                   for p in sorted((self.root / "delegated").glob("*/packet.toml"))]
        return [item["id"] for item in mfg.awaiting_contract(self.root, packets)]

    def test_a_finished_proof_first_packet_awaits_its_public_contract(self):
        self.proof_first()
        self.assertEqual(self.waiting(), ["P"])
        self.quiet(mfg.watch, self.root)
        self.assertIn("public contract missing", self.out.getvalue())
        self.assertIn("AnalysisBase.Lp.Extra", self.out.getvalue())
        self.assertIn("Have notes and challenges written for 1", self.out.getvalue())

    def test_unfinished_or_unlanded_work_isnt_listed(self):
        self.proof_first(status="claimed")
        self.assertEqual(self.waiting(), [])
        self.proof_first(landed=False)
        (self.root / self.MODULE).unlink(missing_ok=True)
        self.assertEqual(self.waiting(), [])

    def test_a_task_with_a_note_follows_the_ordinary_route(self):
        self.proof_first()
        self.assertNotIn("T", self.waiting())

    def test_a_recorded_exemption_needs_its_reason(self):
        self.proof_first(extra='public_contract = "exempt"\n')
        self.assertEqual(self.waiting(), ["P"])
        self.proof_first(extra='public_contract = "exempt"\npublic_contract_reason = "Helper lemmas only."\n')
        self.assertEqual(self.waiting(), [])

    def test_a_note_whose_challenge_is_solved_there_ends_the_wait(self):
        self.proof_first()
        configs = project.load_challenges(self.root)
        module = configs[CHALLENGE]["solution_module"]
        path = "lean/" + module.replace(".", "/") + ".lean"
        text = (self.root / "delegated/P/packet.toml").read_text(encoding="utf-8")
        (self.root / "delegated/P/packet.toml").write_text(text.replace(self.MODULE, path), encoding="utf-8")
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text("proof\n", encoding="utf-8")
        self.assertEqual(self.waiting(), [])


class PacketMigrationTests(unittest.TestCase):
    def test_the_torus_trial_never_lands(self):
        root = Path(__file__).resolve().parent.parent
        self.assertIs(mfg.load_packet(root, "TORUS-TRIAL")["land"], False)

    def test_every_packet_names_task_records_that_exist(self):
        root = Path(__file__).resolve().parent.parent
        tasks = project.load_tasks(root)
        for packet in sorted((root / "delegated").glob("*/packet.toml")):
            data = mfg.tomllib.loads(packet.read_text(encoding="utf-8"))
            self.assertNotIn("task", data, packet)
            self.assertTrue(data["tasks"], packet)
            for name in data["tasks"]:
                self.assertIn(name, tasks, packet)

    def test_every_note_of_a_delegated_challenge_is_covered(self):
        """A note whose proof a packet allows must be in that packet, or it can't be closed."""
        root = Path(__file__).resolve().parent.parent
        configs = project.load_challenges(root)
        tasks = project.load_tasks(root)
        for packet in sorted((root / "delegated").glob("*/packet.toml")):
            data = mfg.tomllib.loads(packet.read_text(encoding="utf-8"))
            if all(tasks.get(name, {}).get("status") in ("done", "refuted") for name in data["tasks"]):
                continue  # Finished and landed: a task added later for its challenge isn't its own.
            solutions = {c["challenge_module"] for c in configs.values()
                         if project.module_path(root, c["solution_module"]).relative_to(root).as_posix()
                         in data["allowed_paths"]}
            for name, task in tasks.items():
                # A task that is already done or refuted has nothing left for a packet to close.
                if task.get("challenge") in solutions and task.get("status") not in ("done", "refuted"):
                    self.assertIn(name, data["tasks"], packet)



class UnlikeMainTests(unittest.TestCase):
    def test_a_copy_of_mains_own_change_is_not_the_branchs_change(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)

            def git(*args):
                subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=root,
                               check=True, capture_output=True)

            git("init", "-q", "-b", "main")
            (root / "TASK.md").write_text("one\n")
            git("add", "-A"); git("commit", "-q", "-m", "base")
            git("checkout", "-q", "-b", "work/X")
            (root / "TASK.md").write_text("one\ntwo\n")
            (root / "proof.lean").write_text("theorem x : True := trivial\n")
            git("add", "-A"); git("commit", "-q", "-m", "work")
            git("checkout", "-q", "main")
            self.assertEqual(sorted(mfg.branch_changes(root, "work/X")), ["TASK.md", "proof.lean"])
            (root / "TASK.md").write_text("one\ntwo\n")
            git("add", "-A"); git("commit", "-q", "-m", "main makes the same change")
            self.assertEqual(mfg.branch_changes(root, "work/X"), ["proof.lean"])

if __name__ == "__main__":
    unittest.main()
