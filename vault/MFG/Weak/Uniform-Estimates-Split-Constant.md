---
type: "theorem"
title: "Uniform estimates with a separate coercivity constant"
summary: "Solutions of the value-regularized power-growth variational inequality are bounded by a constant depending only on d, on the constant of the lower and zero-momentum bounds, on α, β and on a bound for the potential, whatever the constant of the bound on DpH."
tags: ["mfg", "power-growth", "a-priori-estimates", "variational-inequality"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.uniform_estimates_split"]
challenge: "Challenges.MFG.Weak.PowerGrowthAprioriSplit"
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $c > 0$, $\alpha > 1$, $\beta > 0$, $R \ge 0$, and write $\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$, $\bar\beta' = (\beta + 1)/\beta$ ([[Power-Growth-Exponents]]). Then there is $C_0 > 0$ such that, for every $H$, $D_pH$ with (H1), (A1) ([[Power-Growth-Monotone-Hypothesis]]) and the simple power-growth hypothesis (A2) ([[Power-Growth-Hypothesis]]) with exponents $\alpha$, $\beta$ and **any** constant $C$, such that $H$ satisfies the [[Power-Growth-Coercivity-Bounds|coercivity bounds]] with constants $(c, \alpha, \beta)$, for every $V \in L^{\bar\beta'}([0,1)^d)$ ([[Power-Growth-Coordinate-Setting]]; no periodicity is assumed) with $\|V\|_{L^{\bar\beta'}} \le R$, every $\varepsilon \ge 0$ and every $w = (m, u)$ in the cone $K$ of nonnegative densities of $X = L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ ([[Power-Growth-Product-Space]], [[Torus-Measure]], [[Torus-Sobolev-Space]]) with

$$
\langle A(w) + \varepsilon J(w), v - w \rangle \ge 0 \quad \text{for every } v \in K,
$$

where $A$ is the [[Power-Growth-MFG-Operator|mean-field game operator]] and $J$ the [[Power-Growth-Value-Regularizer|value regularizer]], so that the operator is $A + \varepsilon J$, we have $\|m\|_{L^{\bar\beta}}^{\bar\beta} + \|u\|_{W^{1,\bar\gamma}}^{\bar\gamma} \le C_0$ and $\|w\|_X \le C_0$.

Here $A$ is the mean-field game operator: for $w = (m, u) \in K$ and $z = (\eta, v) \in X$,

$$
\langle A(w), z \rangle = \int_{[0,1)^d} \Bigl(\bigl(-u - H^{\mathrm{fin}}(x, Du, m) + V\bigr)\,\eta + F(x, Du, m) \cdot Dv + (m - 1)\,v\Bigr)\,dx,
$$

with $H^{\mathrm{fin}}(x, p, m) = H(x, p, m)$ for $m > 0$ and the supremum of $H(x, p, m')$ over $m' > 0$ otherwise, the flux $F(x, p, m) = m\,D_pH(x, p, m)$ for $m > 0$ and $0$ otherwise ([[Power-Growth-Boundary-Extensions]]), and $A(w) = 0$ for $w \notin K$. The value regularizer is the $\bar\gamma$-Laplacian of the value component, with no density term:

$$
\langle J(w), z \rangle = \int_{\mathbb{T}^d} |u|^{\bar\gamma - 2}\,u\,v\,dx + \int_{\mathbb{T}^d} |Du|^{\bar\gamma - 2}\,Du \cdot Dv\,dx,
$$

where $|Du|$ is the Euclidean length of the gradient. So $\langle J(w), (\eta, 0) \rangle = 0$ and $\langle J(w), w \rangle \ge 0$. The norms and the sup norm of $p$ in the coercivity bounds are as in [[Uniform-Estimates-Split-Constant-Regularizer]].

## Why it matters

This is the estimate the weak power-growth theorem of Ferreira, Gomes and Ucer applies to the solutions $w_\varepsilon$ of the problems regularized in both the Hamiltonian ($H^\varepsilon$) and the operator ($\varepsilon J$): their $D_pH^\varepsilon$ constant blows up as $\varepsilon \to 0$, while the lower and zero-momentum bounds hold with one constant. It gives the bounded sequence from which the limit is extracted by weak compactness.

## Proof idea

It is [[Uniform-Estimates-Split-Constant-Regularizer]] with $J$ the value regularizer, which vanishes on density directions and is nonnegative on the diagonal.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the theorem on uniform estimates for $(m_\varepsilon, u_\varepsilon)$ under weak power growth (lines 1881–1899 of the revised source), with the argument of lines 1190–1275.
- The paper states the estimate for its regularized Hamiltonians $H^\varepsilon$; the theorem holds for any Hamiltonian with the hypotheses and the two bounds with constant $c$, and its constant depends only on $d$, $c$, $\alpha$, $\beta$, $R$. Other differences are those of [[Uniform-Estimates-Split-Constant-Regularizer]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Weak.PowerGrowthAprioriSplit`

**Lean:** `MFG.Weak.PowerGrowth.uniform_estimates_split`, in `MFG.Weak.PowerGrowthAprioriSplit`

```lean
MFG.Weak.PowerGrowth.uniform_estimates_split (d : ℕ) {c α β R : ℝ} (hc : 0 < c) (hα : 1 < α)
  (hβ : 0 < β) (hR : 0 ≤ R) :
  ∃ C₀,
    0 < C₀ ∧
      ∀ (H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ)
        (DpH :
          MFG.Systems.PowerGrowth.Point d →
            MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d)
        (hmon : MFG.Systems.PowerGrowth.HypothesisMonotone H DpH)
        (hpow : MFG.Systems.PowerGrowth.HypothesisPowerGrowth H DpH),
        hpow.α = α →
          hpow.β = β →
            MFG.Weak.PowerGrowth.CoercivityBounds H c α β →
              ∀ (V : MFG.Systems.PowerGrowth.Field d)
                (hV :
                  MFG.Systems.PowerGrowth.MemLpPer
                    (ENNReal.ofReal (MFG.Systems.PowerGrowth.betaBar' hpow.β)) V),
                MeasureTheory.lpNorm V (ENNReal.ofReal (MFG.Systems.PowerGrowth.betaBar' hpow.β))
                      (MFG.Systems.PowerGrowth.cubeMeasure d) ≤
                    R →
                  ∀ (ε : ℝ),
                    0 ≤ ε →
                      ∀ w ∈ MFG.Weak.PowerGrowth.K hpow,
                        (∀ v ∈ MFG.Weak.PowerGrowth.K hpow,
                            0 ≤
                              (MFG.Weak.PowerGrowth.regularizedOperator hmon hpow hV ε w) (v - w)) →
                          ‖w.1‖ ^ MFG.Systems.PowerGrowth.betaBar hpow.β +
                                ‖w.2‖ ^ MFG.Systems.PowerGrowth.gammaBar hpow.α hpow.β ≤
                              C₀ ∧
                            ‖w‖ ≤ C₀
```

**Proof record:** [[Uniform-Estimates-Split-Constant.proof]]

## Lean dependencies

- [[Power-Growth-Coercivity-Bounds]]
- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Power-Growth-Product-Space]]
- [[Power-Growth-Value-Regularizer]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
