---
type: "theorem"
title: "Non-Reflexivity of Endpoint Sequence Spaces"
summary: "None of the real Banach sequence spaces ℓ¹, ℓ∞, or c₀ is reflexive."
tags: ["lp-spaces", "sequence-spaces", "reflexivity", "non-reflexivity"]
aliases: ["Endpoint-Sequence-Spaces-Not-Reflexive", "Brezis Proposition 11.21"]
lean: ["AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive"]
challenge: "Challenges.AnalysisBase.Lp.SequenceSpaces"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

None of the real sequence spaces $\ell^1(\mathbb{N})$, $\ell^\infty(\mathbb{N})$, or $c_0(\mathbb{N})$ is reflexive: the canonical evaluation embedding into the bidual is not surjective for any of the three spaces.

## Why it matters

These endpoint spaces provide the canonical examples of non-reflexive Banach spaces in functional analysis, contrasting with $\ell^p$ for $1 < p < \infty$.

## Proof idea

For $c_0$, pull back the summation functional $u \mapsto \sum_n u_n$ on $\ell^1$ via $(c_0)^\star \simeq_{\mathrm{li}} \ell^1$ to obtain $\Lambda \in (c_0)^{\star\star}$; any $x \in c_0$ representing $\Lambda$ would satisfy $x_n = 1$ for all $n$, contradicting $x_n \to 0$. Since $c_0$ embeds isometrically as a closed subspace of $\ell^\infty$ and reflexivity passes to closed subspaces, $\ell^\infty$ is not reflexive. For $\ell^1$, if it were reflexive then the bounded standard basis $(e_n)$ would have a weakly convergent subsequence $(e_{\varphi(k)})$, but testing against the bounded functional $u \mapsto \sum_k u_{\varphi(2k)}$ gives $1$ on even indices and $0$ on odd indices, a contradiction.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 11, Section 11.3, Proposition 11.21, printed p. 360.
- **Differences:** Brezis Proposition 11.21 also includes the space $c$ of convergent sequences; the Lean theorem covers the three spaces $\ell^1$, $\ell^\infty$, and $c_0$ (`lp (fun _ : ℕ => ℝ) 1`, `lp (fun _ : ℕ => ℝ) ∞`, `ZeroAtInftyContinuousMap ℕ ℝ`). Reflexivity is expressed as `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ _)`.
- **Vacuity check:** Closed conjunction of three non-surjectivity statements on concrete Mathlib Banach spaces; no vacuity issues.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 11.21, p. 360] restricted: the book also includes the space $c$ of convergent sequences, which ours omits, and ours states non-reflexivity as non-surjectivity of `NormedSpace.inclusionInDoubleDual`. Anchor: "are not reflexive".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.SequenceSpaces`

**Lean:** `AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive`, in `AnalysisBase.Lp.SequenceSpaces`

```lean
AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive :
  ¬Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(lp (fun x => ℝ) 1)) ∧
    ¬Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(lp (fun x => ℝ) ⊤)) ∧
      ¬Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ))
```

**Proof record:** [[Endpoint-Sequence-Spaces-Not-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
