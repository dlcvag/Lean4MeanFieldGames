# Fidelity comparison: Cylinder-Weak-Derivative-Zero-On-Zero-Set

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans–Gariepy Theorem 4.4(iv), `Df = 0` a.e. on `{f = 0}`, for the weak time derivative and for each weak spatial derivative on `(0,T) × 𝕋^d`, in the approved D3 sense. The conclusion `∀ᵐ z, f z = 0 → g z = 0` is exactly "a.e. on `{f = 0}`". No `excess` hypothesis.

## Source premises (read before the Lean)

Evans–Gariepy 2015, `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 4.4(iv) (p. 153): for `f ∈ W^{1,p}(U)`, `Df = 0` `L^n`-a.e. on `{f = 0}`. Weak derivatives per Definition 4.1 (p. 143), `C^1_c` tests, unique a.e. Quantified over all `f` and componentwise.

## Project definitions used

`HasWeakTimeDeriv` and `HasWeakSpaceDeriv i` from `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` (each: `Integrable f`, `Integrable g`, the pairing identity against periodic `C^1` tests, vanishing at both time faces for the time derivative) and `cylinderMeasure d T`. Adopted by decision D3 (`pending_decisions.md` line 13; `docs/SPEC_CHANGES.md`, "3 November 2026"). As argued in the positive-part comparisons, both predicates are equivalent to the standard `L^1` weak partial derivative on the cylinder.

## Note against source

States the two parts (time; each spatial `i`) with `g` universally quantified over weak derivatives of `f`. Discloses the global `L^1` requirement in place of `W^{1,1}_loc`. Nothing lost: since `g` is any weak derivative, and weak derivatives are unique a.e., this is the source's claim.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Sobolev.CylinderLattice` and to `lean/AnalysisBase/Sobolev/CylinderLattice.lean` line 835 (checked). The `∀ᵐ` is with respect to `cylinderMeasure d T`, i.e. a.e. on `(0,T) × 𝕋^d`.

## Proof sketch (single-direction generalization)

By the positive-part results (true for one partial derivative, see the comparisons for `Cylinder-Time-Positive-Part` and `Cylinder-Space-Positive-Part`), `f^+` and `f^-` have weak derivatives `1_{f>0} g` and `−1_{f<0} g`. By linearity `f = f^+ − f^-` has weak derivative `1_{f≠0} g`, and uniqueness of weak derivatives in `L^1` against these test classes (dense enough to separate `L^1` functions on the cylinder) gives `g = 1_{f≠0} g` a.e. True.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | cylinder setting: plan.md section 14 and decision D3 (`pending_decisions.md` line 13; `docs/SPEC_CHANGES.md`, 3 November 2026) |
| `T : ℝ` | ruled | same (plan.md section 14; decision D3; docs/SPEC_CHANGES.md`, 3 November 2026) |
| `f : ℝ × UnitAddTorus (Fin d) → ℝ` | source | `f` |
| `g` (time part, universally quantified) | source | `f_t` |
| time hypothesis field `Integrable f` | ruled | D3 definition, `docs/SPEC_CHANGES.md` 3 November 2026 |
| time hypothesis field `Integrable g` | ruled | same (docs/SPEC_CHANGES.md` 3 November 2026 ) |
| time hypothesis field pairing against tests with `InteriorTime T` | source | Definition 4.1 for `t` |
| `i : Fin d` | source | coordinate `x_i` |
| `g` (space part, universally quantified) | source | `f_{x_i}` |
| space hypothesis field `Integrable f` | ruled | D3 definition, `docs/SPEC_CHANGES.md` 3 November 2026 |
| space hypothesis field `Integrable g` | ruled | same (docs/SPEC_CHANGES.md` 3 November 2026 ) |
| space hypothesis field pairing against all periodic `C^1` tests | source | Definition 4.1 for `x_i`; one direction only is a generalization by the sketch, plan.md section 14 |

## Vacuity and junk values

Integrability bundled; no junk integrals; the conclusion is a genuine a.e. statement. For `T ≤ 0` the measure is 0 and the statement trivial; for `T > 0` it is non-trivial (e.g. `f(t,x) = sin(2πx_1)·t(T−t)`).

## Constants and witnesses

None.
