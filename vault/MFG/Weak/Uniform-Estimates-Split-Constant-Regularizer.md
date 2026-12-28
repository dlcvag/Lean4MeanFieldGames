---
type: "theorem"
title: "Uniform estimates with a separate coercivity constant, any regularizer"
summary: "Solutions of the regularized power-growth variational inequality are bounded by a constant depending only on d, on the constant of the lower and zero-momentum bounds, on α, β and on a bound for the potential, whatever the constant of the bound on DpH."
tags: ["mfg", "power-growth", "a-priori-estimates", "variational-inequality"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer"]
challenge: "Challenges.MFG.Weak.PowerGrowthAprioriSplit"
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $c > 0$, $\alpha > 1$, $\beta > 0$, $R \ge 0$. Write $\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$ and $\bar\beta' = (\beta + 1)/\beta$ ([[Power-Growth-Exponents]]). Then there is $C_0 > 0$ with the following property.

Let $H$ and $D_pH$ satisfy the regularity and Lasry–Lions monotonicity hypotheses (H1) and (A1) ([[Power-Growth-Monotone-Hypothesis]]) and the simple power-growth hypothesis (A2) ([[Power-Growth-Hypothesis]]) with exponents $\alpha$, $\beta$ and **any** constant $C$, and suppose that $H$ satisfies the [[Power-Growth-Coercivity-Bounds|coercivity bounds]] with constants $(c, \alpha, \beta)$. Let $V$ be a potential in $L^{\bar\beta'}$ of the unit cube $[0,1)^d$ ([[Power-Growth-Coordinate-Setting]]; no periodicity is assumed), with $\|V\|_{L^{\bar\beta'}} \le R$. Let $X = L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ ([[Power-Growth-Product-Space]]) on the torus with its probability Haar measure ([[Torus-Measure]], [[Torus-Sobolev-Space]]), normed by the maximum of the two norms, the norm of $W^{1,\bar\gamma}$ being the maximum of the $L^{\bar\gamma}$ norm of $u$ and the largest of the $L^{\bar\gamma}$ norms of its weak partial derivatives. Let $K \subset X$ be the cone of pairs $(m, u)$ with $m \ge 0$ almost everywhere, and $A : X \to X^*$ the [[Power-Growth-MFG-Operator|mean-field game operator]] of the power-growth variational formulation, whose pairing at $w = (m, u) \in K$ with $z = (\eta, v)$ is

$$
\langle A(w), z \rangle = \int_{[0,1)^d} \Bigl(\bigl(-u - H^{\mathrm{fin}}(x, Du, m) + V\bigr)\,\eta + F(x, Du, m) \cdot Dv + (m - 1)\,v\Bigr)\,dx
$$

where $m$, $u$, $Du$, $\eta$, $v$, $Dv$ are representatives on the unit cube, $H^{\mathrm{fin}}(x, p, m) = H(x, p, m)$ for $m > 0$ and $H^{\mathrm{fin}}(x, p, m)$ is the supremum of $H(x, p, m')$ over $m' > 0$ otherwise, and the flux $F(x, p, m)$ is $m\,D_pH(x, p, m)$ for $m > 0$ and $0$ otherwise ([[Power-Growth-Boundary-Extensions]]; $A$ is $0$ off $K$). Let $J : X \to X^*$ be any map, $\varepsilon \ge 0$, and $w \in K$ such that $\langle J(w), (\eta, 0) \rangle = 0$ for every $\eta \in L^{\bar\beta}$, $\langle J(w), w \rangle \ge 0$, and

$$
\langle A(w) + \varepsilon J(w), v - w \rangle \ge 0 \quad \text{for every } v \in K.
$$

Then $\|m\|_{L^{\bar\beta}}^{\bar\beta} + \|u\|_{W^{1,\bar\gamma}}^{\bar\gamma} \le C_0$ and $\|w\|_X \le C_0$.

## Why it matters

The weak power-growth theorem of Ferreira, Gomes and Ucer regularizes $H$ by infimal convolution with $|q| + |q|^\alpha$. The regularized Hamiltonians $H^\varepsilon$ satisfy the lower and zero-momentum bounds uniformly in $\varepsilon$, but their $D_pH^\varepsilon$ constant blows up as $\varepsilon \to 0$. This theorem gives the uniform bound on the regularized solutions that the passage to the limit needs. [[Uniform-Estimates-Split-Constant]] is its instance for the value regularizer.

## Proof idea

The proof is that of `MFG.Weak.PowerGrowth.uniform_estimates_of_regularizer`, line by line, with $c$ in place of $C$ wherever a bound of $H$ is read. The energy identity at the solution, with the Legendre lower bound $m\,D_pH \cdot p - m H \ge m^{\beta+1}/c - c\,m$ (from convexity in $p$ and the zero-momentum bound), bounds the mean of $u$ below by $\|m\|^{\bar\beta}/c$ minus a linear term. The Hamilton–Jacobi inequality with the lower bound of $H$ bounds the mean of $u$ above by $\|V\| + c(\|m\|^\beta + 1)$. Together they bound $\|m\|$ and the mean of $u$. The Hamilton–Jacobi inequality and the lower bound then give $|Du|^\alpha \le c(c+1)(m^\beta + |u| + |V| + 1)$ pointwise, and Poincaré–Wirtinger closes the gradient estimate. The bound on $D_pH$, and so $C$, enters only through the integrability facts behind the energy identity and the Hamilton–Jacobi inequality, never in a constant.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the theorem on uniform estimates for $(m_\varepsilon, u_\varepsilon)$ under weak power growth (lines 1881–1899 of the revised source), whose proof follows the simple power-growth estimate (lines 1190–1275) line by line.
- The paper proves the estimate for the regularized Hamiltonians of the weak growth theorem; here it is stated for any Hamiltonian with (H1), (A1), (A2) for some constant, and the two bounds with a constant $c$, which is how the weak growth proof uses it. The constant $C_0$ is quantified before the Hamiltonian, so it depends only on $d$, $c$, $\alpha$, $\beta$ and $R$, and not on $C$, $\varepsilon$ or the solution.
- The regularizer is any $J$ that ignores densities and is nonnegative on the diagonal at the solution; the paper's is the value regularizer. The norm of $p$ is the sup norm; see [[Power-Growth-Coercivity-Bounds]].
- The paper's bound is on $\|m\|^{\bar\beta} + \|u\|^{\bar\gamma}$; the theorem also bounds $\|w\|_X$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Weak.PowerGrowthAprioriSplit`

**Lean:** `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer`, in `MFG.Weak.PowerGrowthAprioriSplit`

```lean
MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer (d : ℕ) {c α β R : ℝ} (hc : 0 < c)
  (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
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
                  ∀ (J : MFG.Weak.PowerGrowth.X hpow → StrongDual ℝ (MFG.Weak.PowerGrowth.X hpow))
                    (ε : ℝ),
                    0 ≤ ε →
                      ∀ w ∈ MFG.Weak.PowerGrowth.K hpow,
                        (∀
                            (η :
                              ↥(MeasureTheory.Lp ℝ
                                  (ENNReal.ofReal (MFG.Systems.PowerGrowth.betaBar hpow.β))
                                  (AnalysisBase.Domains.torusMeasure d))),
                            (J w) (η, 0) = 0) →
                          0 ≤ (J w) w →
                            (∀ v ∈ MFG.Weak.PowerGrowth.K hpow,
                                0 ≤ ((MFG.Weak.PowerGrowth.A hmon hpow hV + ε • J) w) (v - w)) →
                              ‖w.1‖ ^ MFG.Systems.PowerGrowth.betaBar hpow.β +
                                    ‖w.2‖ ^ MFG.Systems.PowerGrowth.gammaBar hpow.α hpow.β ≤
                                  C₀ ∧
                                ‖w‖ ≤ C₀
```

**Proof record:** [[Uniform-Estimates-Split-Constant-Regularizer.proof]]

## Lean dependencies

- [[Power-Growth-Coercivity-Bounds]]
- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Exponents]]
- [[Power-Growth-Hypothesis]]
- [[Power-Growth-MFG-Operator]]
- [[Power-Growth-Monotone-Hypothesis]]
- [[Power-Growth-Product-Space]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
