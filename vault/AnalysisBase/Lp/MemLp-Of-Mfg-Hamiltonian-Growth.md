---
type: "theorem"
title: "Hamiltonian growth gives the dual density exponent"
summary: "Mixed momentum, density, and potential growth puts the Hamiltonian in the required dual Lp space."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth"]
challenge: "Challenges.AnalysisBase.Lp.GrowthExponents"
task: "MEMLP-OF-MFG-HAMILTONIAN-GROWTH"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space, let $E$ be a normed additive commutative
group, and let $\alpha,\beta>1$ and $C\ge0$. Set
$\beta'=\beta/(\beta-1)$ and $\gamma=\alpha\beta'$. Let
$p:\Omega\to E$ and $m,V,H:\Omega\to\mathbb R$ satisfy
$p\in L^\gamma(\mu;E)$, $m\in L^\beta(\mu)$, and $V\in L^{\beta'}(\mu)$.
Assume $H$ is almost everywhere strongly measurable and that almost everywhere,
$$
\lvert H(z)\rvert\le C\bigl(\|p(z)\|^\alpha+\lvert m(z)\rvert^{\beta-1}+\lvert V(z)\rvert\bigr).
$$
Then $H\in L^{\beta'}(\mu)$. Neither finiteness of $\mu$ nor nonnegativity of $m$
is required.

## Why it matters

This places the Hamiltonian in the dual space of the density variation. Paired with
[[MemLp-Smul-Of-Mfg-Drift-Growth]], it gives the two nonlinear integrability estimates
needed for the MFG operator.

## Proof idea

The identities $\gamma/\alpha=\beta'$ and $\beta/(\beta-1)=\beta'$ put both power
terms in $L^{\beta'}$. Add the potential term, multiply by $C$, and use the measurable
growth bound to dominate $H$.

## Fidelity

Source: Gomes–Üçer, `main.tex`, lines 1472–1475, using the Hamiltonian estimate H2
of the plan and the lower bound at line 616; see `GU_EARLY_PLAN.md`, section 8,
deliverable L1. This abstract growth adapter retains every planned hypothesis. It does
not itself derive the pointwise Hamiltonian bound. The density is allowed to be signed
because the estimate uses its absolute value. All exponents are finite and their positivity
is proved from $\alpha,\beta>1$. The plan supplies no book reference or book line numbers
for this deliverable.

Lean declaration: `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth` in
`AnalysisBase.Lp.GrowthExponents`.

## References

- [@gomesExistenceStructureFirstOrder2026, Proposition 3.1, proof, p. 23] variant: the paper shows that $H(t,x,D\upsilon,\mu) \in L^{\beta'}(Q)$ inside the proof that the operator $A$ is well defined, from the bound $|H| \le C(|D\upsilon|^\alpha + \mu^{\beta-1} + V)$ (its (2.7) and (2.5)), for $\mu \ge 0$ on the finite-measure cylinder $Q$. Ours is the abstract integrability step, on any measure space with values of $p$ in a normed group, and $m$ may be signed. It does not derive the pointwise bound from the Hamiltonian assumptions. Anchor: "first establish that the operator is well-defined".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.GrowthExponents`

**Lean:** `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth`, in `AnalysisBase.Lp.GrowthExponents`

```lean
AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : MeasureTheory.Measure Ω} {a b C : ℝ} (ha : 1 < a)
  (hb : 1 < b) (hC : 0 ≤ C) {p : Ω → E} {m V H : Ω → ℝ}
  (hp : MeasureTheory.MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
  (hm : MeasureTheory.MemLp m (ENNReal.ofReal b) μ)
  (hV : MeasureTheory.MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
  (hH : MeasureTheory.AEStronglyMeasurable H μ)
  (hgrowth : ∀ᵐ (z : Ω) ∂μ, |H z| ≤ C * (‖p z‖ ^ a + |m z| ^ (b - 1) + |V z|)) :
  MeasureTheory.MemLp H (ENNReal.ofReal (b / (b - 1))) μ
```

**Proof record:** [[MemLp-Of-Mfg-Hamiltonian-Growth.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
