---
type: "theorem"
title: "Isometric Identification of the Dual of a Quotient Space with the Annihilator"
summary: "For a closed subspace M of a real normed space E, the adjoint of the quotient map is a linear isometry from (E / M)' onto the annihilator M^perp."
tags: ["analysis", "functional-analysis", "quotient-spaces", "annihilators"]
aliases: ["Brezis Proposition 11.9"]
lean: ["AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Quotients"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $M \subseteq E$ be a closed linear subspace, and let $\pi : E \to E / M$ be the canonical quotient projection. Then its Banach adjoint $\pi^* : (E / M)' \to E'$, given by $\pi^* f = f \circ \pi$, satisfies:
- $R(\pi^*) = M^\perp = \{g \in E' \mid \forall x \in M,\; g(x) = 0\}$;
- $\|\pi^* f\|_{E'} = \|f\|_{(E / M)'}$ for every $f \in (E / M)'$;
- there exists a surjective linear isometry $e : (E / M)' \simeq_{\mathrm{li}} M^\perp$ such that $e(f) = f \circ \pi$ for every $f \in (E / M)'$.

## Why it matters

This canonical isometry $(E / M)' \cong M^\perp$ lets dual questions about quotient spaces (such as reflexivity of $E / M$) be translated directly into subspace questions inside $E'$.

## Proof idea

Any $f \in (E / M)'$ pulls back to $f \circ \pi \in M^\perp$, and conversely any $g \in M^\perp$ factors continuously through $\pi$ via `Submodule.liftQL`. Because the quotient norm of $\pi(x)$ is the infimum of $\|x + m\|$ over $m \in M$, the operator norms of $f$ and $f \circ \pi$ coincide, giving the surjective linear isometry.

## Fidelity

This is Brezis (2011), Proposition 11.9, printed p. 353, generalized from a Banach space to any real normed space $E$ since completeness is not needed. Vacuity check: holds for any closed subspace $M$ of any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Quotients`

**Lean:** `AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry`, in `AnalysisBase.FunctionalAnalysis.Quotients`

```lean
AnalysisBase.FunctionalAnalysis.quotient_dual_annihilator_isometry.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed ↑M) :
  (↑(ContinuousLinearMap.precomp ℝ M.mkQL)).range =
      Submodule.orthogonalBilin (topDualPairing ℝ E).flip M ∧
    (∀ (f : StrongDual ℝ (E ⧸ M)), ‖(ContinuousLinearMap.precomp ℝ M.mkQL) f‖ = ‖f‖) ∧
      ∃ e, ∀ (f : StrongDual ℝ (E ⧸ M)), ↑(e f) = f ∘SL M.mkQL
```

**Proof record:** [[Quotient-Dual-Annihilator-Isometry.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
