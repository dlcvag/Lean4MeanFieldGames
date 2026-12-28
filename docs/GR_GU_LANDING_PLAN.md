# Plan: landing the Gomes–Ricciardi and Gomes–Üçer formalizations

Written 24 November 2026. Nothing has been built, merged or changed. The figures below come from
`git` on the branches, not from a build.

## 1. What there is

All the work is on **one branch, `feat/gr-paper`** (local tip `48568de1`, one commit ahead of
`origin/feat/gr-paper`; checked out in a separate worktree). Every
other `gr-*` and `gu-*` branch, and `work/BV-SECTIONAL-BRIDGE`, is an ancestor of it, so landing it
lands them all.

| | Files | Lean lines | State, by the branch's own summaries |
|---|---|---|---|
| Gomes–Üçer package (`examples/GomesUcer2026/lean/`) | 159 | 31,660 | All four challenge theorems proved (`weak_exists`, `weak_is_strong`, `maximal_u_exists`, `strong_exists`), in the cylinder model `ℝ × 𝕋ᵈ`, with a bridge to the challenge's cube model. Summary: `docs/proposals/GU-SUMMARY.md` on the branch. |
| Gomes–Ricciardi package (`examples/GomesRicciardi2026/`) | 145 | 28,074 | New package, not on `main` at all. `thm:mainalt` (rectangle) proved in both halves with the challenge's signatures; the open point `TerminalTraceAttained` was removed on 17 November by a barrier argument. The smooth-domain `thm:main` is not formalized (draft statements and design only). Summary: `docs/proposals/GR-SUMMARY.md`. |
| Library (`lean/AnalysisBase`, `lean/PDEBase`) | 220 | about 55,000 | Cylinder BV (114 files, 29,276 lines), Sobolev on the cylinder (45 files), domains, convexity, Lp, time spaces, four Hamilton–Jacobi files. |

The branch's summaries say no `sorry` and only the three allowed axioms. None of it has been
challenge-checked by `mfg.py`, and none of it is reviewed.

`main` has the Gomes–Üçer challenge, its `Spec/`, 32 vault notes, ledger rows and a misprint list,
but none of the proofs. For Gomes–Ricciardi, `main` has only the bibliography entry and the paper.

## 2. What stands between the branch and `main`

1. **The branch is 1,140 commits behind `main`** (base 15 November). A trial merge with `git
   merge-tree` gives only two textual conflicts: `lean/AnalysisBase/Convex/Perspective.lean` (added
   on both sides) and `docs/SPEC_CHANGES.md`. The real work is what doesn't conflict in text but
   breaks the build: the removal of EllipticPDE proofs, the `Spec/` moves (including the one landed
   on 23 November), renamed or moved library declarations, and library results added on `main` since
   15 November under the same names. Only a build will show these.
2. **The rules have changed since the branch was written.** The coherence gate now requires a
   definition cited by a note or challenge to sit in a `Spec/` or `Interface/` module, and a note for
   every declaration a statement uses. A paper's challenge must stand alone (Mathlib and TauCeti
   only), and its `Spec/` must be an identical copy. The forbidden-construct scan and the kernel
   replay must pass. One file is over the 1,000-line limit: `SectionalBridge.lean` (1,125 lines,
   Codex's).
3. **Gomes–Ricciardi has none of the records**: no vault notes, no ledger rows, no misprint list, no
   book chapter, and a challenge the branch itself calls provisional. The gap the branch found in the
   paper's printed argument (lines 2028–2036, the terminal trace) is a `[[finding]]` and must be
   recorded as one, with any misprints.
4. **Landing proves target notes, so it needs audits.** The four Gomes–Üçer theorem notes on `main`
   (`GU-Theorem-Weak-Exists`, `-Weak-Is-Strong`, `-Maximal-U-Exists`, `-Strong-Exists`) become proved,
   so `land` requires a passing audit of each from every model family but the author's: Codex and
   Antigravity for Claude's work. The same will hold for the Gomes–Ricciardi notes once written.
5. **Your decisions on the departures from the papers.** By the rule to follow the paper's proof,
   each departure needs your acceptance. Gomes–Ricciardi lists departures D1–D13 and findings F1–F8
   (`GR-SUMMARY.md`, sections 2 and 12), and seventeen design questions R-Q1 to R-Q17. Gomes–Üçer
   proves everything in a cylinder model and translates to the challenge's cube model. The branch's
   last commit records your answers to the nine smooth-domain questions; nothing records answers on
   the rectangle's departures.

## 3. Proposed order

Each stage lands on its own. One Lean build at a time throughout, and at most two agents.

**Stage 0. Your decisions (no build).** Read `GR-SUMMARY.md` sections 2, 3 and 12 and
`GU-SUMMARY.md` section 1, and say which departures you accept. I can turn them into a short
question list first.

**Stage 1. Bring the branch up to date (one worktree, builds under the slot).** In a fresh worktree
on a new branch `land/gr-gu` cut from `feat/gr-paper`, merge `main`, resolve the two conflicts, and
build `AnalysisBase` and `PDEBase` until they compile; then each package. Repair breakage by
following `main`'s names; where `main` has gained an equivalent of a branch lemma, use `main`'s and
delete the branch's. Split `SectionalBridge.lean`. Run `mfg.py check`. Nothing is proved anew in
this stage.

**Stage 2. Land the library part.** Write vault notes for the library results a statement uses or
that are top-level (`bv_time_trace_green`, `anisotropic_compactness`, `adaptedMax_weak_type`, the
half-mollifier and cube–torus–cylinder dictionary results, and so on; the full list comes from
`coherence` after Stage 1), with challenges where the result is a target, and move the definitions
statements cite into `Spec/`. Land the library alone. Its notes then queue for audits like any
others.

**Stage 3. Land Gomes–Üçer.** Run `check_challenge` on the package against the unchanged challenge,
dispatch Codex's audit of the four theorem notes, and you start Antigravity's audit. Then `land`.

**Stage 4. Land Gomes–Ricciardi.** Make the challenge final from your Stage 0 answers (any change is
logged in `docs/SPEC_CHANGES.md`), write its `Spec/` copy, vault notes for its definitions and
results, the misprint list `paper_registry/misprints/GomesRicciardi2026.md`, the terminal-trace
finding, and the book chapter. Check the challenge, then audits as in Stage 3, then `land`.

**Later.** The smooth-domain `thm:main` of Gomes–Ricciardi, from `DESIGN-SMOOTH.md` and your nine
answers.

## 4. Who does it

Stages 1 to 4 are several days of work with long builds, best run in one dedicated session working
in its own worktree and never on `main` until `land`. Codex runs only when you ask, one job at a
time. The audits by Antigravity are yours to start.
