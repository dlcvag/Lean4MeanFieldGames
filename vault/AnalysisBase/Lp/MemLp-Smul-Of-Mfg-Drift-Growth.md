---
type: "theorem"
title: "Drift growth gives the dual gradient exponent"
summary: "The mixed drift estimate places the density-weighted flux in the dual gradient space."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth"]
challenge: "Challenges.AnalysisBase.Lp.GrowthExponents"
task: "MEMLP-SMUL-OF-MFG-DRIFT-GROWTH"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space, let $E$ be a normed additive commutative
group, and let $F$ be a real normed vector space. Let $\alpha,\beta>1$ and $C\ge0$,
and set $\beta'=\beta/(\beta-1)$, $\gamma=\alpha\beta'$, and
$\gamma'=\gamma/(\gamma-1)$. Let $p:\Omega\to E$, $m,V:\Omega\to\mathbb R$,
and $D:\Omega\to F$. Assume $p\in L^\gamma$, $m\in L^\beta$,
$V\in L^{\beta'}$, and $D$ is almost everywhere strongly measurable. Suppose
almost everywhere,
$$
\|D(z)\|\le C\left(\|p(z)\|^{\alpha-1}
+|m(z)|^{(\alpha-1)(\beta-1)/\alpha}
+|V(z)|^{(\alpha-1)/\alpha}\right).
$$
Then $z\mapsto m(z)D(z)$ belongs to $L^{\gamma'}(\mu;F)$. No finite-measure
assumption or nonnegativity hypothesis on $m$ is needed.

## Why it matters

Applied after [[AestronglyMeasurable-Nemytskii-Euclidean]], it puts the flux
$mD_pH$ in the dual space for momentum variations.

## Proof idea

Multiply the three drift terms by $|m|$ and apply the power and Holder estimates.
The identities
$1/\beta+(\alpha-1)/\gamma=1/\gamma'$ and
$1/\beta+((\alpha-1)/\alpha)/\beta'=1/\gamma'$ handle the momentum and potential
terms, while $(1+(\alpha-1)(\beta-1)/\alpha)\gamma'=\beta$ handles the density term.

## Fidelity

Source: Gomes–Üçer, `main.tex`, lines 615 and 1477–1479; see
`GU_EARLY_PLAN.md`, section 8, deliverable L2. The theorem assumes the displayed
growth bound for a measurable field $D$; identifying it with the composed gradient uses
the separate measurability results. All Holder exponent relations are consequences proved
inside the proof, not additional hypotheses. It retains the full range $\alpha,\beta>1$,
including $1<\gamma<2$, consistently with owner point 5. The plan supplies no book
reference or book line numbers for this deliverable.

Lean declaration: `AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth` in
`AnalysisBase.Lp.GrowthExponents`.

## References

- [@gomesExistenceStructureFirstOrder2026, Proposition 3.1, proof, p. 23] variant: the paper bounds $|\mu D_pH(t,x,D\upsilon,\mu) \cdot D\nu|$ using its (2.4) and shows that each of the three terms is integrable by H\"older's inequality against $D\nu \in L^\gamma$, on the finite-measure cylinder and with $\mu \ge 0$. Ours is the resulting membership $m D \in L^{\gamma'}$ before pairing with $D\nu$, for a measurable field $D$ obeying the growth bound, on any measure space, with $m$ signed. Anchor: "Each of the three resulting terms is integrable".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.GrowthExponents`

**Lean:** `AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth`, in `AnalysisBase.Lp.GrowthExponents`

```lean
AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth.{u_1, u_2, u_3} {Ω : Type u_1} {E : Type u_2}
  {F : Type u_3} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : MeasureTheory.Measure Ω} {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C) {p : Ω → E}
  {m V : Ω → ℝ} {D : Ω → F} (hp : MeasureTheory.MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
  (hm : MeasureTheory.MemLp m (ENNReal.ofReal b) μ)
  (hV : MeasureTheory.MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
  (hD : MeasureTheory.AEStronglyMeasurable D μ)
  (hgrowth :
    ∀ᵐ (z : Ω) ∂μ,
      ‖D z‖ ≤ C * (‖p z‖ ^ (a - 1) + |m z| ^ ((a - 1) / a * (b - 1)) + |V z| ^ ((a - 1) / a))) :
  MeasureTheory.MemLp (fun z => m z • D z)
    (ENNReal.ofReal (a * (b / (b - 1)) / (a * (b / (b - 1)) - 1))) μ
```

**Proof record:** [[MemLp-Smul-Of-Mfg-Drift-Growth.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
