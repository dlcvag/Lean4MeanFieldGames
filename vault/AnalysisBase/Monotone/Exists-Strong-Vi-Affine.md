---
type: "theorem"
title: "Strong variational inequality in affine coordinates"
summary: "A monotone, coercive, hemicontinuous operator has a strong VI solution in coordinates centred at an admissible origin."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.exists_strong_vi_affine"]
challenge: "Challenges.AnalysisBase.Monotone.AffineVariationalInequality"
task: "EXISTS-STRONG-VI-AFFINE"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $X$ be a real normed space whose canonical map into its continuous bidual is surjective.
Let $Y$ be a real vector space, $i:X\to Y$ an injective linear map, and $z_0\in Y$.
Let $K\subseteq X$ be closed and convex, with $0\in K$, and let $A:Y\to X'$ be a map into
the continuous dual of $X$. Suppose $B(x)=A(z_0+i(x))$ is
[[Monotone-Operator|monotone]] and [[Hemicontinuous-Operator|hemicontinuous]] on $K$, and
$$
\frac{\langle A(z_0+i(x))-A(z_0),x\rangle}{\|x\|}\longrightarrow+\infty
\quad\text{as }\|x\|\longrightarrow\infty,\quad x\in K.
$$
Then there is $x\in K$ such that
$$
\langle A(z_0+i(x)),y-x\rangle\geq0\qquad\text{for every }y\in K.
$$
Thus $z_0+i(x)$ is the physical solution, with competitors $z_0+i(y)$ and differences tested
in $X$ coordinates. The affine space $z_0+i(X)$ uses the topology and norm transported from
$X$; no topology on the ambient $Y$ is assumed.

## Why it matters

Prescribed terminal data give an affine admissible space. Centring at an admissible lift
allows the existing strong VI theorem to apply to the corresponding homogeneous coordinates.

## Proof idea

Apply [[Strong-VI-Reflexive]] to $B$. Since $i(0)=0$, the displayed limit is exactly
[[Coercive-Operator|project coercivity]] for $B$, with reference point $0\in K$.

## Fidelity

The source is Gomes–Üçer (2026), `main.tex`, definition `def:prelim` at lines 1130–1140,
theorem `thm:monotone.abstract-weak` at 1168–1184, and the application at 1456 and 1550.
The explicit centred quotient occurs at line 1545. These are the references for V1 in
`GU_EARLY_PLAN.md`, section 9; no separate book line reference is supplied there.

The statement preserves every binder and hypothesis of V1. Following point 4 for the owner
in section 12 of the plan, the origin is admissible because $0\in K$. The norm is that of
the coordinate difference, resolving the paper's affine typing and coercivity denominator.
This does not assert equivalence of the paper's and project's denominators at arbitrary
reference points. Injectivity of $i$ identifies physical points uniquely; the proof of the
coordinate inequality itself does not use it. The conclusion supplies a coordinate $x$,
with the physical solution obtained as $z_0+i(x)$.

If $K$ is bounded, the limit is along the empty restricted cobounded filter, as intended by
the existing coercivity definition; $K$ is nevertheless nonempty. The value of division by
zero at $x=0$ has no effect on this limit. No complete-space assumption is added: surjectivity
of the canonical bidual map is the project's reflexivity hypothesis.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.AffineVariationalInequality`

**Lean:** `AnalysisBase.Monotone.exists_strong_vi_affine`, in `AnalysisBase.Monotone.AffineVariationalInequality`

```lean
AnalysisBase.Monotone.exists_strong_vi_affine.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (hX : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ X)) (i : X →ₗ[ℝ] Y)
  (hi : Function.Injective ⇑i) (z₀ : Y) {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K)
  (hzero : 0 ∈ K) (A : Y → StrongDual ℝ X)
  (hmono : AnalysisBase.Monotone.IsMonotoneOperator K fun x => A (z₀ + i x))
  (hcoer :
    Filter.Tendsto (fun x => (A (z₀ + i x) - A z₀) x / ‖x‖)
      (Bornology.cobounded X ⊓ Filter.principal K) Filter.atTop)
  (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K fun x => A (z₀ + i x)) :
  ∃ x ∈ K, ∀ y ∈ K, 0 ≤ (A (z₀ + i x)) (y - x)
```

**Proof record:** [[Exists-Strong-Vi-Affine.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]
<!-- generated:end -->
