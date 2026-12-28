# Cylinder-First-Order-HJB-Unique: Claude's comparison

Verdict: PASS

A stepping stone under the 22 November 2026 ruling: classical `C¹` periodic solutions on the torus cylinder, where Evans proves uniqueness of viscosity solutions on `R^n`. The Statement names the restriction (periodic `C¹` cylinder test functions), the Fidelity section says what Evans's theorem states and that this note proves less, and the statement is true (sketch below). The Lean, the challenge and the note agree.

## Premises from the source, written before reading the Lean

**Evans (2010)**, §10.2 (`literature/books/foundations/Evans2010.pdf`, printed pp. 586–587).
- Problem (1): `u_t + H(Du, x) = 0` in `R^n × (0, T]`, `u = g` on `t = 0`, with `T > 0` fixed.
- A viscosity solution is bounded and uniformly continuous, `u = g` at `t = 0`, with the viscosity inequalities at interior points.
- Lemma (Extrema at a terminal time), p. 586: the viscosity inequalities extend to `t₀ = T`.
- Assumption (3), p. 587: `|H(p,x) − H(q,x)| ≤ C|p − q|`, `|H(p,x) − H(p,y)| ≤ C|x − y|(1 + |p|)`.
- Theorem 1 (Uniqueness of viscosity solution), p. 587: under (3), there is at most one viscosity solution of (1). Quantifiers: for all `H` satisfying (3), all `g`, any two viscosity solutions agree on `R^n × [0, T]`.

## Comparison

**Source against note.** The note is the classical case: both solutions are globally `C¹` and spatially periodic, the problem is posed backward from `t = T` (the time reversal `s = T − t` turns `−u_t + H = 0` with terminal data into Evans's `u_s + H = 0` with initial data), and `H` may depend on time and need not be Lipschitz. The Fidelity section quotes Evans's theorem and its hypotheses accurately, says the lemma on p. 586 is only the endpoint lemma, and says that the note is a restricted case that does not cover non-`C¹` viscosity solutions (its example `|sin 2πx|` with `H = 0` is right) and does not count as Evans's theorem.

**Note against Lean.** `C1PeriodicTest d` is a `ContDiff ℝ 1` function on `ℝ × ℝ^d`, integer-periodic in `x`; `toCylinder`, `timeDeriv`, `spaceDeriv i` evaluate it and its classical partials (`fderiv` applied to `(1,0)` and `(0, e_i)`) at the cell representative of a torus point. Since the function is `C¹`, the `fderiv` values are genuine. `heq₁`, `heq₂` are the PDE on `[0, T] × T^d`, `hT_eq` the equal terminal data, and the conclusion is equality on `[0, T] × T^d`. The challenge `Challenges.MFG.Uniqueness.TimeDependentComparison` states the same signature verbatim, importing only Mathlib and `AnalysisBase.Spec.Sobolev.Cylinder`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | Evans's dimension `n`. |
| `T : ℝ`, `hT : 0 < T` | source | Evans fixes `T > 0`. |
| `H : ℝ × T^d → ℝ^d → ℝ` | ruled (plan.md section 14) | Generalizes Evans's `H(p, x)` satisfying (3): time-dependent and arbitrary; the sketch below shows no regularity of `H` is needed for `C¹` solutions. |
| `u₁ u₂ : C1PeriodicTest d` | ruled (plan.md section 7, restricted statements, 22 November 2026) | Classical periodic solutions in place of bounded uniformly continuous viscosity solutions on `R^n`; named in the Statement and disclosed in Fidelity. |
| `heq₁`, `heq₂` | source | Problem (1), time-reversed, on the closed interval. |
| `hT_eq` | source | The common datum `g` (at the terminal time after time reversal). |

**Proof sketch, which I checked.** Let `w = u₁ − u₂` and `v = w − ε(T − t)` for `ε > 0`. `v` is continuous and periodic, so it attains its maximum on `[0, T] × T^d` at some `(t₀, x₀)`. If `t₀ < T`, then `D_x w(t₀, x₀) = 0` (interior maximum in `x`), so `Du₁ = Du₂` there and the two equations give `∂_t u₁ = ∂_t u₂`, hence `∂_t v(t₀, x₀) = ε > 0`, contradicting maximality on `[t₀, T]`. So the maximum is at `t = T`, where `v = 0`; thus `w ≤ ε(T − t) ≤ εT`, and letting `ε → 0`, `w ≤ 0`. Exchanging `u₁` and `u₂` gives equality. No continuity of `H` is used.

**Vacuity and junk values.** `fderiv` is applied only to `ContDiff ℝ 1` functions, so no junk derivative enters. No integral or division. Hypotheses satisfiable (`H = 0`, `u₁ = u₂ = 0`).

**Definitions.** `C1PeriodicTest`, `toCylinder`, `timeDeriv`, `spaceDeriv`, `cylinderSection`, `torusSection`, `IsPeriodic`: concrete; `torusSection` picks the representative in the half-open unit cell, and periodicity makes every value independent of that choice. No `Classical.choose`.

**Constants and witnesses.** None.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

**Remark (not a failure).** The challenge's docstring for `cylinder_firstOrder_hjb_unique` still cites "§10.2, printed p. 586"; the note's corrected Fidelity section points to Theorem 1 on p. 587. The docstring could be updated to match.
