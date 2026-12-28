---
type: "theorem"
title: "Lasry–Lions identity for mean-quadratic coupling"
summary: "The Lasry–Lions pairing of the empirical-mean quadratic coupling equals −κ‖m̄₁ − m̄₂‖² for any unit-integral L¹ functions with finite first moments."
tags: ["mfg", "linear-quadratic", "lasry-lions-monotonicity", "project-lemma"]
aliases: []
lean: ["MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["MR2928378", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\kappa \in \mathbb{R}$, and let $m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$ be Lebesgue integrable functions on Euclidean space $\mathbb{R}^d$ satisfying $\int_{\mathbb{R}^d} m_1(x)\,dx = 1$ and $\int_{\mathbb{R}^d} m_2(x)\,dx = 1$, such that the first-moment integrands $x \mapsto m_1(x) x$ and $x \mapsto m_2(x) x$ are integrable on $\mathbb{R}^d$. Write $\bar{m}_1 = \int_{\mathbb{R}^d} m_1(x) x\,dx$ and $\bar{m}_2 = \int_{\mathbb{R}^d} m_2(x) x\,dx$. Then the Lasry–Lions difference product
$$
x \longmapsto \left(\frac{\kappa}{2}\lVert x - \bar{m}_1 \rVert^2 - \frac{\kappa}{2}\lVert x - \bar{m}_2 \rVert^2\right)(m_1(x) - m_2(x))
$$
is Lebesgue integrable on $\mathbb{R}^d$, and
$$
\int_{\mathbb{R}^d} \left(\frac{\kappa}{2}\lVert x - \bar{m}_1 \rVert^2 - \frac{\kappa}{2}\lVert x - \bar{m}_2 \rVert^2\right)(m_1(x) - m_2(x))\,dx = -\kappa \lVert \bar{m}_1 - \bar{m}_2 \rVert^2.
$$

## Why it matters

This identity clarifies the sign tension in linear-quadratic mean-field games: a herding coupling ($\kappa > 0$) aids single-agent coercivity in [[Ergodic-LQG-MFG-Isotropic-Exists]] and [[Ergodic-LQG-MFG-Equilibrium-Iff]] yet is anti-monotone in the Lasry–Lions sense (enabling non-uniqueness when $q = 0$), whereas crowd aversion ($\kappa \le 0$) is Lasry–Lions monotone.

## Proof idea

Expanding $\lVert x - \bar{m}_i \rVert^2 = \lVert x \rVert^2 - 2\langle x, \bar{m}_i \rangle + \lVert \bar{m}_i \rVert^2$ cancels the quadratic term $\lVert x \rVert^2$ pointwise, leaving
$$
-\kappa \langle \bar{m}_1 - \bar{m}_2, m_1(x) x - m_2(x) x \rangle + \frac{\kappa}{2}\bigl(\lVert \bar{m}_1 \rVert^2 - \lVert \bar{m}_2 \rVert^2\bigr)(m_1(x) - m_2(x)).
$$
Each summand is integrable from the $L^1$ and first-moment hypotheses without any second-moment assumption. Integrating over $\mathbb{R}^d$, the second term vanishes because $\int (m_1 - m_2) = 1 - 1 = 0$, and commuting the continuous linear functional $\langle \bar{m}_1 - \bar{m}_2, \cdot \rangle$ with the Bochner integral yields $-\kappa \langle \bar{m}_1 - \bar{m}_2, \bar{m}_1 - \bar{m}_2 \rangle = -\kappa \lVert \bar{m}_1 - \bar{m}_2 \rVert^2$.

## Fidelity

Sources: Bardi (2012) (`MR2928378`), §2–3, pp. 246–250; Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §1.1.5, eq. (1.22), printed p. 13 (which defines the Lasry–Lions monotonicity pairing). No source prints this identity: it is a project lemma, a direct computation from the definition of the Lasry–Lions pairing in GPV (1.22), and Bardi's paper, which treats the linear-quadratic setting, is not in `literature/`, so its pages above are not checked. The Lean theorem states the exact algebraic-integral identity for the isotropic empirical-mean coupling $\frac{\kappa}{2}\lVert x - \bar{m} \rVert^2$ on $\mathbb{R}^d$ for any signed $L^1$ functions of unit integral and finite first moment, without requiring $m_i \ge 0$ or finite second moments.

Vacuity checks: Integrability of $m_1$, $m_2$, $x \mapsto m_1(x) x$, and $x \mapsto m_2(x) x$ is assumed, and integrability of the Lasry–Lions product is proved explicitly, so all Bochner integrals are genuine. No derivatives or divisions by parameters occur.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity {d : ℕ} (κ : ℝ)
  {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hm₁ : MeasureTheory.Integrable m₁ MeasureTheory.volume)
  (hm₂ : MeasureTheory.Integrable m₂ MeasureTheory.volume)
  (h1₁ : ∫ (x : EuclideanSpace ℝ (Fin d)), m₁ x = 1)
  (h1₂ : ∫ (x : EuclideanSpace ℝ (Fin d)), m₂ x = 1)
  (hxm₁ : MeasureTheory.Integrable (fun x => m₁ x • x) MeasureTheory.volume)
  (hxm₂ : MeasureTheory.Integrable (fun x => m₂ x • x) MeasureTheory.volume) :
  have bar_m₁ := ∫ (x : EuclideanSpace ℝ (Fin d)), m₁ x • x;
  have bar_m₂ := ∫ (x : EuclideanSpace ℝ (Fin d)), m₂ x • x;
  MeasureTheory.Integrable
      (fun x => (κ / 2 * ‖x - bar_m₁‖ ^ 2 - κ / 2 * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x))
      MeasureTheory.volume ∧
    ∫ (x : EuclideanSpace ℝ (Fin d)),
        (κ / 2 * ‖x - bar_m₁‖ ^ 2 - κ / 2 * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x) =
      -κ * ‖bar_m₁ - bar_m₂‖ ^ 2
```

**Proof record:** [[Mean-Quadratic-Coupling-Lasry-Lions-Identity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
