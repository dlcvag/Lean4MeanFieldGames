---
type: "theorem"
title: "Spacetime coupling positivity from strict local monotonicity"
summary: "If a continuous local coupling is strictly increasing in density, then distinct continuous spatially periodic densities have strictly positive spacetime Lasry–Lions pairing."
tags: ["mfg", "uniqueness", "monotonicity", "time-dependent", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.spacetime_coupling_pos_of_strictMono"]
challenge: "Challenges.MFG.Uniqueness.TimeDependent"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T \in \mathbb{R}$ with $T > 0$, let $F : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $m_1, m_2 : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $m_1(t, \cdot)$ and $m_2(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $m_1, m_2$ and $F$ are jointly continuous on their domains;
- for every $t \in (0, T)$ and $x \in \mathbb{R}^d$, the map $r \mapsto F(t, x, r)$ is strictly increasing;
- there exist $t_0 \in [0, T]$ and $x_0 \in \mathbb{R}^d$ such that $m_1(t_0, x_0) \ne m_2(t_0, x_0)$.

Then, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
0 < \int_0^T \int_{(0,1]^d} \bigl(F(t, x, m_1(t, x)) - F(t, x, m_2(t, x))\bigr)\bigl(m_1(t, x) - m_2(t, x)\bigr)\, dx\, dt.
$$

## Why it matters

It connects pointwise strict monotonicity of a local coupling $F(t, x, \cdot)$ to the integral Lasry–Lions monotonicity hypothesis used in [[Periodic-MFG-Unique-Classical]].

## Proof idea

By monotonicity of $F(t, x, \cdot)$, the continuous integrand $g(t, x) = (F(t, x, m_1) - F(t, x, m_2))(m_1 - m_2)$ is nonnegative on $(0, T) \times \mathbb{R}^d$, so its iterated integral is nonnegative. If it vanished, then $g$ would vanish almost everywhere on $(0, T) \times (0, 1)^d$ and hence everywhere on the open set $(0, T) \times (0, 1)^d$ by continuity, forcing $m_1 = m_2$ there by strict monotonicity. Translating $x_0$ into $[0, 1]^d$ by periodicity and approaching $(t_0, z_0)$ from inside $(0, T) \times (0, 1)^d$ via convex combinations with $(T/2, (1/2, \dots, 1/2))$ contradicts $m_1(t_0, x_0) \ne m_2(t_0, x_0)$.

## Fidelity

Project lemma: no source prints this statement. Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, equation (1.22), printed p. 13, defines Lasry–Lions monotonicity as positivity of the pairing for distinct probability distributions, allowing nonlocal couplings. This note is a sufficient condition for that kind of positivity in the local case, and is not a restatement of (1.22): here $m_1, m_2$ are arbitrary continuous periodic functions, not necessarily probability densities (for example $F(t,x,r)=r$, $m_1=1$, $m_2=0$ satisfies it), and the hypothesis is pointwise strict increase of $F(t,x,\cdot)$ for interior times. The proof idea above is the project's own.

Vacuity check: joint continuity of $F, m_1, m_2$ ensures the integrand is continuous on the compact closure $[0, T] \times [0, 1]^d$, hence genuinely integrable on $(0, T) \times (0, 1]^d$; no `fderiv` or division appears; the hypotheses are satisfiable (e.g. $T = 1$, $F(t, x, r) = r$, $m_1 = 1$, $m_2 = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependent`

**Lean:** `MFG.Uniqueness.spacetime_coupling_pos_of_strictMono`, in `MFG.Uniqueness.TimeDependent`

```lean
MFG.Uniqueness.spacetime_coupling_pos_of_strictMono {d : ℕ} {T : ℝ} (hT : 0 < T)
  (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hm₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m₁ t))
  (hm₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m₂ t))
  (hm₁_cont : Continuous (Function.uncurry m₁)) (hm₂_cont : Continuous (Function.uncurry m₂))
  (hF_cont : Continuous fun q => F q.1 q.2.1 q.2.2)
  (hF_mono : ∀ t ∈ Set.Ioo 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), StrictMono (F t x))
  (hdiff : ∃ t ∈ Set.Icc 0 T, ∃ x, m₁ t x ≠ m₂ t x) :
  0 <
    ∫ (t : ℝ) in Set.Ioo 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x)
```

**Proof record:** [[Spacetime-Coupling-Pos-Of-StrictMono.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
