---
type: "theorem"
title: "Hölder interpolation for Lq norms of density powers"
summary: "For d > 2, θ > 1, β > 0, and 1 < q < d/(d - 2), Hölder's inequality interpolates the Lq norm of m^(θβ) between ∫ m^β and the critical Sobolev-exponent integral ∫ m^(2* θβ / 2)."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_of_kappa", "AnalysisBase.Lp.integral_rpow_mul_le_of_sobolev_bound"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $d > 2$, $\theta > 1$, $\beta > 0$, and $1 < q < d / (d - 2)$, and set $s = 2 d / (d - 2)$ and
$$
\kappa = \frac{d + 2 q - d q}{q ((\theta - 1) d + 2)}.
$$
Let $m : \alpha \to \mathbb{R}$ be $\mu$-almost-everywhere non-negative such that $m^\beta$ and $m^{s \theta \beta / 2}$ are integrable with respect to $\mu$.
- Then $m^{q \theta \beta}$ is integrable with respect to $\mu$ and
$$
\left(\int_\alpha m^{q \theta \beta} \, d\mu\right)^{1 / q} \le \left(\int_\alpha m^\beta \, d\mu\right)^{\theta \kappa} \left(\int_\alpha m^{s \theta \beta / 2} \, d\mu\right)^{2 (1 - \kappa) / s}.
$$
- If in addition $C_S > 0$, $G \ge 0$, and $\left(\int_\alpha m^{s \theta \beta / 2} \, d\mu\right)^{2 / s} \le C_S (1 + G)$, then $m^{q \theta \beta}$ is integrable and
$$
\left(\int_\alpha m^{q \theta \beta} \, d\mu\right)^{1 / q} \le C_S^{1 - \kappa} \left(\int_\alpha m^\beta \, d\mu\right)^{\theta \kappa} \left(1 + G^{1 - \kappa}\right).
$$

## Why it matters

This interpolation inequality drives the Moser-type iterative $L^p$ bootstrapping for the density $m$ in stationary and time-dependent mean-field games when $d > 2$.

## Proof idea

Verify that $0 < \kappa < 1$ and $q \theta \beta = (q \theta \kappa) \beta + (2 q (1 - \kappa) / s) (s \theta \beta / 2)$ with conjugate Hölder exponents $1 / (q \theta \kappa)$ and $1 / (2 q (1 - \kappa) / s)$. Applying Hölder's inequality to $m^{q \theta \beta}$ yields the first estimate and integrability. For the second, substitute the Sobolev bound and apply the subadditivity inequality $(1 + G)^{1 - \kappa} \le 1 + G^{1 - \kappa}$ for $0 < 1 - \kappa < 1$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Lemma 4.14, eqs. (4.24)–(4.25), printed p. 42, on an arbitrary measure space with real dimension parameter $d > 2$. The torus Sobolev estimate used in eq. (4.25) is abstracted as the explicit hypothesis `hsob`.

Vacuity check: a.e. non-negativity of $m$ and integrability of both endpoint powers are assumed, and integrability of $m^{q \theta \beta}$ is concluded, ensuring none of the Bochner integrals defaults to zero.

## References

- [@GPV, Lemma 4.14, proof, Hölder step (4.24), p. 42] generalized: the printed lemma and its proof are for a smooth non-negative $m$ on $\mathbb T^d$ with $\int m=1$, with the Sobolev inequality on $\mathbb T^d$ applied to the second factor and an unspecified constant $C$; this note works on an arbitrary measure space with a real $d>2$, takes the Sobolev estimate as the explicit hypothesis `hsob` (giving the constant $C_S^{1-\kappa}$ in the second item), and proves integrability of $m^{q\theta\beta}$. Anchor: "be a smooth, non-negative function".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_of_kappa`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_of_kappa.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {d θ β q : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β) (hq1 : 1 < q)
  (hqd : q < d / (d - 2)) {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
  (hm_β : MeasureTheory.Integrable (fun x => m x ^ β) μ)
  (hm_sob : MeasureTheory.Integrable (fun x => m x ^ (2 * d / (d - 2) * (θ * β) / 2)) μ) :
  have s := 2 * d / (d - 2);
  have κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2));
  MeasureTheory.Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
    (∫ (x : α), m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
      (∫ (x : α), m x ^ β ∂μ) ^ (θ * κ) *
        (∫ (x : α), m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s)
```

**Proof record:** [[Density-Power-Lq-Holder-Interpolation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
