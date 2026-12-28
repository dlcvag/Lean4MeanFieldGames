# Report for `HOPF-LAX-VALUE-FUNCTION`

## Summary of Results Stated and Proved

In `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean` (namespace `PDEBase.HamiltonJacobi`), we
formalized and proved L. C. Evans, *Partial Differential Equations*, 2nd ed.
(`evansPartialDifferentialEquations2010`), Section 3.3.2, Theorem 4 (*Hopf–Lax formula*, printed
pp. 123–124, PDF pp. 139–140), with matching proposals in `docs/proposals/HOPF-LAX-VALUE-FUNCTION.md`:

1. **`PDEBase.HamiltonJacobi.hopfLax_isLeast`** (proposed note `Hopf-Lax-Minimizer-Exists`, Evans
   §3.3.2, Theorem 4, eq. (21) and Step 3, pp. 123–124):
   For $L : \mathbb{R}^n \to \mathbb{R}$ convex (`ConvexOn ℝ Set.univ L`) and superlinear
   (`Superlinear L`), $g : \mathbb{R}^n \to \mathbb{R}$ $K$-Lipschitz (`LipschitzWith K g`),
   $x \in \mathbb{R}^n$, and $t > 0$, `hopfLax L g x t` is the least element (`IsLeast`) of
   $\{ t L(t^{-1}(x - y)) + g(y) \mid y \in \mathbb{R}^n \}$. In particular, the infimum defining
   `hopfLax` is attained at some $y_0 \in \mathbb{R}^n$, proved via continuity of finite-valued
   convex functions on $\mathbb{R}^n$, superlinear coercivity (`Superlinear.exists_bound` at slope
   $K + 1$), and compactness of closed Euclidean balls (`IsCompact.exists_isMinOn`).

2. **`PDEBase.HamiltonJacobi.hopfLax_value_function`** (proposed note `Hopf-Lax-Value-Function`,
   Evans §3.3.2, Theorem 4, eqs. (17) and (21), pp. 123–124):
   Under the same hypotheses on $L$, $g$, $x$, and $t > 0$:
   - for every curve $w \in C^1([0, t]; \mathbb{R}^n)$ (`ContDiffOn ℝ 1 w (Set.Icc 0 t)`), the
     Lagrangian running cost $s \mapsto L(\mathrm{derivWithin}\,w\,[0, t]\,s)$ is
     `IntervalIntegrable` on `0..t`;
   - `hopfLax L g x t` is the least element (`IsLeast`) of the set of augmented action values
     $\int_0^t L(\dot{w}(s))\,ds + g(w(0))$ over all $w \in C^1([0, t]; \mathbb{R}^n)$ with
     $w(t) = x$ (attained along the optimal straight-line curve
     $s \mapsto y_0 + (s / t)(x - y_0)$ and bounded below via Jensen's inequality on $(0, t]$);
   - the infimum (`sInf`) of those augmented action values equals `hopfLax L g x t`.

## What Mathlib and the Library Already Had

- **Lean4MFG library (`lean/PDEBase/HamiltonJacobi/HopfLax.lean`):**
  Already defined `hopfLaxInf`, `hopfLax`, and `Superlinear`, and proved `Superlinear.exists_bound`,
  `hopfLax_of_pos`, `hopfLaxInf_semigroup` (Evans §3.3.2, Lemma 1), and `hopfLax_lipschitz` /
  `hopfLax_lipschitzOn` (Evans §3.3.2, Lemma 2). Attainment of the Hopf–Lax minimum and the
  variational value-function identity (Theorem 4) were not yet in the library.
- **Lean4MFG convex analysis (`lean/AnalysisBase/Convex/`):**
  Has static convex duality and Fenchel–Moreau biconjugation (`Duality.lean`, `Biconjugation.lean`),
  corresponding to Evans §3.3.2, Theorem 3, not the dynamic variational representation of `hopfLax`.
- **Mathlib:**
  Provided `ConvexOn.continuousOn` (automatic continuity of finite-valued convex functions on open
  subsets of finite-dimensional spaces), `ConvexOn.map_set_average_le` (integral Jensen inequality
  for set averages), `MeasureTheory.setAverage_eq`, and
  `intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc` (second fundamental theorem of
  calculus for `C^1` functions on `[a, b]` using `derivWithin`).

## What Is Left Out

Nothing from Theorem 4 of Section 3.3.2 is left out; both the variational representation (17)–(21)
and attainment of the minimum in (21) (Step 3 on p. 124) are stated and proved without `sorry`.

## New Public Definitions

None. Both theorems are stated entirely in terms of the existing `PDEBase.HamiltonJacobi.hopfLax`
and `PDEBase.HamiltonJacobi.Superlinear` definitions from `lean/PDEBase/HamiltonJacobi/HopfLax.lean`
and standard Mathlib predicates (`ConvexOn`, `LipschitzWith`, `ContDiffOn`, `derivWithin`,
`IntervalIntegrable`, `intervalIntegral`, `IsLeast`, `sInf`).

## Design Notes and Non-Vacuity Checks

- **Curve class and within-derivatives:** Following Evans §3.3.1 (p. 115) and Step 1 of Theorem 4
  (p. 124), admissible curves are formalized on $[0, t]$ via `ContDiffOn ℝ 1 w (Set.Icc 0 t)` with
  velocity `derivWithin w (Set.Icc 0 t) s` (matching `PDEBase.Control.euler_lagrange_equations`).
  Because $t > 0$, `Set.Icc 0 t` has `UniqueDiffOn`, so `derivWithin w (Set.Icc 0 t) s` is uniquely
  determined by $w|_{[0, t]}$ at every $s \in [0, t]$ and agrees with `deriv w s` on $(0, t)$.
- **Integrability and infimum non-vacuity:** Explicit `IntervalIntegrable` for every $C^1([0, t])$
  curve together with `IsLeast` (for both the finite-dimensional Hopf–Lax family and the variational
  action set) guarantees that no interval integral, `iInf`, or `sInf` on `ℝ` evaluates to a junk `0`.
