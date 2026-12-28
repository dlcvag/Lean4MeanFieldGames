---
type: "theorem"
title: "Isometric Identification of the Dual of a Subspace with the Dual Quotient"
summary: "For a closed subspace M of a real normed space E, restriction E' -> M' has kernel M^perp and descends to a surjective linear isometry E' / M^perp -> M'."
tags: ["analysis", "functional-analysis", "quotient-spaces", "annihilators", "hahn-banach"]
aliases: ["Brezis Proposition 11.10"]
lean: ["AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.Quotients"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $M \subseteq E$ be a closed linear subspace, and let $T : E' \to M'$ be the restriction map $T f = f|_M$. Then:
- $\ker T = M^\perp = \{g \in E' \mid \forall x \in M,\; g(x) = 0\}$;
- for every $f \in E'$, the quotient norm of the coset $[f] \in E' / M^\perp$ equals $\|f|_M\|_{M'}$;
- there exists a surjective linear isometry $e : (E' / M^\perp) \simeq_{\mathrm{li}} M'$ such that $e([f]) = f|_M$ for every $f \in E'$.

## Why it matters

This is the dual companion to $(E / M)' \cong M^\perp$, identifying the continuous dual of any closed subspace $M$ isometrically with the quotient $E' / M^\perp$.

## Proof idea

The kernel of restriction is $M^\perp$ by definition, and every $g \in f + M^\perp$ has the same restriction to $M$ with $\|f|_M\| \le \|g\|$. Conversely, by the Hahn–Banach extension theorem, $f|_M$ extends to a functional $g \in E'$ with $\|g\| = \|f|_M\|$ and $f - g \in M^\perp$, showing both surjectivity and equality of norms.

## Fidelity

This is Brezis (2011), Proposition 11.10, printed p. 354, generalized from a Banach space to any real normed space $E$ since completeness is not needed. Vacuity check: holds for any closed subspace $M$ of any real normed space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.Quotients`

**Lean:** `AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry`, in `AnalysisBase.FunctionalAnalysis.Quotients`

```lean
AnalysisBase.FunctionalAnalysis.subspace_dual_quotient_isometry.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed ↑M) :
  (↑(ContinuousLinearMap.precomp ℝ M.subtypeL)).ker =
      Submodule.orthogonalBilin (topDualPairing ℝ E).flip M ∧
    (∀ (f : StrongDual ℝ E), ‖Submodule.Quotient.mk f‖ = ‖f ∘SL M.subtypeL‖) ∧
      ∃ e, ∀ (f : StrongDual ℝ E), e (Submodule.Quotient.mk f) = f ∘SL M.subtypeL
```

**Proof record:** [[Subspace-Dual-Quotient-Isometry.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
