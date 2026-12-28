---
type: "theorem"
title: "An integrable MFG segment majorant"
summary: "One explicit integrable expression controls the nonlinear pairings along a segment."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.integrable_mfg_segment_majorant"]
challenge: "Challenges.AnalysisBase.Lp.GrowthExponents"
task: "INTEGRABLE-MFG-SEGMENT-MAJORANT"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["codex"]
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space, let $E,F$ be normed additive commutative
groups, and let $\alpha,\beta>1$. Set $\beta'=\beta/(\beta-1)$ and
$\gamma=\alpha\beta'$. Suppose
$p_0,p_1\in L^\gamma(\mu;E)$, $m_0,m_1,\eta\in L^\beta(\mu)$,
$V\in L^{\beta'}(\mu)$, and $q\in L^\gamma(\mu;F)$, with $m_0,m_1,\eta,V$ real-valued.
Put $P(z)=\|p_0(z)\|+\|p_1(z)\|$ and $M(z)=|m_0(z)|+|m_1(z)|$.
Then the following real-valued function is integrable:
$$
\bigl(P^\alpha+M^{\beta-1}+|V|\bigr)|\eta|
+M\bigl(P^{\alpha-1}+M^{(\alpha-1)(\beta-1)/\alpha}
+|V|^{(\alpha-1)/\alpha}\bigr)\|q\|.
$$
Every factor in the display is evaluated at the same point $z$. The measure need not
be finite, and the density fields may be signed.

## Why it matters

The expression is independent of the segment parameter. With the pointwise growth
bounds and continuity it supplies domination for the Hamiltonian and flux pairings
in the dominated-convergence proof of hemicontinuity.

## Proof idea

The sums $P$ and $M$ remain in $L^\gamma$ and $L^\beta$. Use
[[MemLp-Of-Mfg-Hamiltonian-Growth]] and [[MemLp-Smul-Of-Mfg-Drift-Growth]] for their
nonlinear combinations, then pair with $|\eta|$ and $\|q\|$ by Holder's inequality.

## Fidelity

Source: Gomes–Üçer, `main.tex`, line 1497; see `GU_EARLY_PLAN.md`, section 8,
deliverable L3. The formal conclusion proves integrability of this explicit candidate
majorant. It does not state the separate pointwise domination of a particular Hamiltonian
or flux along a segment, nor continuity of the resulting integral; those use the growth
bounds, the segment estimates, and dominated convergence. No unproved domination
premise or additional Holder instance is assumed here. The plan supplies no book
reference or book line numbers for this deliverable.

Lean declaration: `AnalysisBase.Lp.integrable_mfg_segment_majorant` in
`AnalysisBase.Lp.GrowthExponents`.

## References

- [@gomesExistenceStructureFirstOrder2026, Proposition 3.1, proof, hemicontinuity paragraph, p. 23] variant: the paper uses the growth bounds (2.7) and (2.4), the segment estimates for Dv_lambda and mu_lambda, and a fixed integrable majorant to apply dominated convergence. Ours isolates integrability of the explicit sum-of-endpoint-norms majorant on any measure space, with normed-group momentum/test fields and signed real density fields; it does not assert domination of a particular Hamiltonian or flux, or hemicontinuity. Anchor: "Finally, we prove hemicontinuity".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.GrowthExponents`

**Lean:** `AnalysisBase.Lp.integrable_mfg_segment_majorant`, in `AnalysisBase.Lp.GrowthExponents`

```lean
AnalysisBase.Lp.integrable_mfg_segment_majorant.{u_1, u_2, u_3} {Ω : Type u_1} {E : Type u_2}
  {F : Type u_3} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : MeasureTheory.Measure Ω} {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {p₀ p₁ : Ω → E}
  {m₀ m₁ V η : Ω → ℝ} {q : Ω → F}
  (hp₀ : MeasureTheory.MemLp p₀ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
  (hp₁ : MeasureTheory.MemLp p₁ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
  (hm₀ : MeasureTheory.MemLp m₀ (ENNReal.ofReal b) μ)
  (hm₁ : MeasureTheory.MemLp m₁ (ENNReal.ofReal b) μ)
  (hV : MeasureTheory.MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
  (hη : MeasureTheory.MemLp η (ENNReal.ofReal b) μ)
  (hq : MeasureTheory.MemLp q (ENNReal.ofReal (a * (b / (b - 1)))) μ) :
  MeasureTheory.Integrable
    (fun z =>
      ((‖p₀ z‖ + ‖p₁ z‖) ^ a + (|m₀ z| + |m₁ z|) ^ (b - 1) + |V z|) * |η z| +
        (|m₀ z| + |m₁ z|) *
            ((‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) + (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
              |V z| ^ ((a - 1) / a)) *
          ‖q z‖)
    μ
```

**Proof record:** [[Integrable-Mfg-Segment-Majorant.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
