---
type: "theorem"
title: "Growth and strict convexity of a coupling primitive"
summary: "A strictly increasing coupling with uniform power growth has a strictly convex primitive with uniform power growth."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.coupling_primitive"]
challenge: "Challenges.AnalysisBase.Convex.CouplingPrimitive"
task: "COUPLING-PRIMITIVE"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $Z$ be any type, $q>1$, $C>0$, and $f:Z\times\mathbb R\to\mathbb R$. Suppose that, for every $z$, $f(z,\cdot)$ is continuous and strictly increasing on $(0,\infty)$, and that for every $z$ and $m>0$,
$$C^{-1}m^{q-1}-C\le f(z,m)\le C(m^{q-1}+1).$$
There is a constant $K>0$, independent of $z$, such that the primitive
$$F(z,m)=\int_0^m f(z,s)\,ds$$
is strictly convex in $m$ on $[0,\infty)$ and, for every $m\ge0$, the integrand is interval integrable on $[0,m]$ and
$$K^{-1}m^q-K\le F(z,m)\le K(m^q+1).$$
No condition is imposed on the assigned value $f(z,0)$.

## Why it matters

This supplies the density cost used by the half-line conjugate and variational action.

## Proof idea

Bound the integrand on each finite interval, integrate the two power bounds, and absorb the linear term into a smaller positive multiple of $m^q$ plus a constant. The derivative on $(0,\infty)$ is strictly increasing, so the continuous primitive is strictly convex on the closed half-line.

## Fidelity

The statement is exactly G3 of the GR variational plan. It proves interval integrability explicitly, preventing the total integral from concealing a missing hypothesis. Sources: Gomes–Ricciardi, `final_version.tex`, lines 445–449, 617–621 and 637–640. Ekeland–Temam, I §4, pp. 17–20, supplies related power-growth conjugacy background; this integration and strict-convexity result is a derived bridge, not a verbatim theorem from that book.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.CouplingPrimitive`

**Lean:** `AnalysisBase.Convex.coupling_primitive`, in `AnalysisBase.Convex.CouplingPrimitive`

```lean
AnalysisBase.Convex.coupling_primitive.{u_1} {Z : Type u_1} (f : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q)
  (hC : 0 < C) (hcont : ∀ (z : Z), ContinuousOn (f z) (Set.Ioi 0))
  (hmono : ∀ (z : Z), StrictMonoOn (f z) (Set.Ioi 0))
  (hbound :
    ∀ (z : Z) (m : ℝ), 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧ f z m ≤ C * (m ^ (q - 1) + 1)) :
  ∃ K,
    0 < K ∧
      ∀ (z : Z),
        (StrictConvexOn ℝ (Set.Ici 0) fun m => ∫ (s : ℝ) in 0..m, f z s) ∧
          ∀ (m : ℝ),
            0 ≤ m →
              IntervalIntegrable (f z) MeasureTheory.volume 0 m ∧
                K⁻¹ * m ^ q - K ≤ ∫ (s : ℝ) in 0..m, f z s ∧
                  ∫ (s : ℝ) in 0..m, f z s ≤ K * (m ^ q + 1)
```

**Proof record:** [[Coupling-Primitive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
