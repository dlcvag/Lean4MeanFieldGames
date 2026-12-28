# Fidelity audit: Finite-Family-Uniform-Lp-Tails

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

No printed source is claimed (project lemma). Independently reconstructed intended claim: for every finite index family of Lp functions on Euclidean space, at every finite positive exponent, and every positive tolerance, there is one positive radius making all exterior Lp norms smaller than that tolerance. The radius may depend on the whole family, dimension, exponent and tolerance, never on the individual index. At exponent zero the adopted seminorm convention must be checked separately; the infinite exponent cannot be included for constant nonzero functions.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| d : ℕ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; Euclidean dimension, including zero |
| ι : Type* | typing | Index carrier; independent universe allowed |
| E : Type* | typing | Value carrier |
| [Finite ι] | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; finite family |
| [NormedAddCommGroup E] | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; normed additive target |
| [NormedSpace ℝ E] | ruled | plan.md section 14, real normed targets; direct norm-only proof below |
| p : ℝ≥0∞ | ruled | plan.md section 14 explicitly retains tails for 0 ≤ p < 1 |
| hp : p ≠ ∞ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; infinity counterexample below |
| f : ι → EuclideanSpace ℝ (Fin d) → E | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below |
| hf : ∀ i, MemLp (f i) p volume | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; each member measurable and finite seminorm |
| i in hf | typing | Universally ranges over the finite index type |
| HasUniformLpTails: ε : ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; arbitrary tolerance |
| HasUniformLpTails: 0 < ε | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below |
| HasUniformLpTails: ∃ R : ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; chosen before i |
| HasUniformLpTails: 0 < R | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; can enlarge a radius |
| HasUniformLpTails: ∀ i | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; one radius works for all members |
| HasUniformLpTails: exterior eLpNorm < ofReal ε | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proof below; complete definition body |

## Comparison and independent proof

Verdict: PASS

The note explicitly identifies a project lemma, not a transcription, and the Statement matches both `lean/AnalysisBase/Lp/Tails.lean:45` and the challenge. No completeness, finite-dimensionality or positivity-of-dimension assumption is hidden on the value space. A normed real target is within the agreed project setting.

For 0<p<infinity, each scalar nonnegative function ||f_i||^p is integrable. Its integrals outside the increasing closed balls tend to zero by dominated convergence. Taking the positive p-th root gives a radius for each i; the maximum of these finitely many radii and 1 works for the family by monotonicity under restriction. This proof uses only the norm, so is valid for the stated arbitrary real normed target, including incomplete spaces. For p=0, `MemLp` forces a.e. strong measurability, which survives restriction, and the adopted `eLpNorm` is zero. For the empty index type take R=1. At d=0 the exterior of a positive ball is empty. Zero functions witness consistency for every finite exponent.

`HasUniformLpTails` was unfolded in `Spec/Lp/Tails.lean`. Body: PASS (one radius before all indices). Carrier/type: PASS (Euclidean source and normed target). Representative independence: PASS (restriction preserves a.e. equality). Characterization: PASS (monotonicity converts existence of one radius into all sufficiently large radii). Arbitrary-choice dependence: PASS (no chosen function or fallback in the predicate). It is parameterized, not an assumed nullary theorem. Its zero-exponent behavior is conventional, not ordinary integrability; the note discloses this. `eLpNorm` returns infinity on non-a.e.-strongly-measurable functions, so that branch cannot masquerade as a small tail here. No Bochner integral or derivative junk value enters.

The radius depends on epsilon, p, dimension, target and the whole family, never on an index subsequently quantified. Infinity is correctly excluded: in dimension one the singleton constant 1 has exterior essential supremum 1 for every radius. Finite-valued indicators give nontrivial examples at finite p. This is the intended finite-net lemma, not a substitute for Kolmogorov–Riesz.

Citation correction, nonblocking: the parenthetical “§4.5, Remark 20, printed p. 113” does not exist at that location (p. 113 has Remarks 11–12 and Corollary 4.27). The explicit constant-function counterexample is correct independently, and no printed source is claimed for the theorem itself.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed: no warning names this statement or a nullary Prop in its closure. The only warnings concern three unrelated open paper tasks; the sole failure is the already stale built book edition. No files were regenerated. This is a fidelity audit by source and definition inspection, not a new kernel/build certification. The production and challenge signatures agree; no additional section hypotheses were found. Other comparison files and the seeded-test expectations were not read.

