---
type: "theorem"
title: "Dual Representation of the Space of Convergent Sequences"
summary: "Every continuous linear functional on the space c of convergent real sequences is uniquely represented by a pair (u, l_0) in l^1 x R with dual norm equal to ||u||_1 + |l_0|."
tags: ["analysis", "functional-analysis", "sequence-spaces", "duality"]
aliases: ["Brezis Proposition 11.20"]
lean: ["AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $C \subseteq \ell^\infty(\mathbb{N}, \mathbb{R})$ be the closed linear subspace of convergent real sequences ($x \in C \iff \exists l \in \mathbb{R},\; x_n \to l$). Then for every continuous linear functional $\varphi \in C'$, there exist a unique $u \in \ell^1(\mathbb{N}, \mathbb{R})$ and a unique $l_0 \in \mathbb{R}$ such that for every $x \in C$ with $\lim_{n \to \infty} x_n = l$,

$$\varphi(x) = \sum_{k=0}^\infty u_k x_k + l_0 l,$$

and moreover

$$\|u\|_{\ell^1} + \lvert l_0 \rvert = \|\varphi\|_{C'}.$$

## Why it matters

This characterizes $c' \cong \ell^1 \oplus_1 \mathbb{R}$ explicitly, illustrating how a functional on $c$ splits into an $\ell^1$ pairing on $c_0$ plus a point mass at infinity.

## Proof idea

Define $u_k = \varphi(e_k)$ on the standard basis vectors $e_k \in c_0 \subseteq C$ and $l_0 = \varphi(\mathbf{1}) - \sum_{k=0}^\infty u_k$. Testing $\varphi$ on sign vectors shows $u \in \ell^1$ and $\|u\|_{\ell^1} + \lvert l_0 \rvert \le \|\varphi\|$. Truncating any $x \in C$ as $l \cdot \mathbf{1} + \sum_{k < n} (x_k - l) e_k$ and passing to the limit by continuity of $\varphi$ yields the representation formula, the reverse norm bound $\|\varphi\| \le \|u\|_{\ell^1} + \lvert l_0 \rvert$, and uniqueness by evaluating on $e_k$ and $\mathbf{1}$.

## Fidelity

This is Brezis (2011), Proposition 11.20, printed p. 359. The subspace $C$ is passed with its membership characterization `hC`, and the series uses Mathlib's `tsum` (`∑'`). Vacuity check: for $u \in \ell^1$ and $x \in \ell^\infty$, the product $k \mapsto u_k x_k$ is always summable, so `∑'` never defaults to $0$ on a non-summable series.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals`

**Lean:** `AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

```lean
AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation
  (C : Submodule ℝ ↥(lp (fun x => ℝ) ⊤))
  (hC :
    ∀ (x : ↥(lp (fun x => ℝ) ⊤)), x ∈ C ↔ ∃ l, Filter.Tendsto (fun n => ↑x n) Filter.atTop (nhds l))
  (φ : StrongDual ℝ ↥C) :
  ∃ u l₀,
    (∀ (x : ↥C) (l : ℝ),
        Filter.Tendsto (fun n => ↑↑x n) Filter.atTop (nhds l) →
          φ x = ∑' (k : ℕ), ↑u k * ↑↑x k + l₀ * l) ∧
      ‖u‖ + |l₀| = ‖φ‖ ∧
        ∀ (u' : ↥(lp (fun x => ℝ) 1)) (l₀' : ℝ),
          (∀ (x : ↥C) (l : ℝ),
              Filter.Tendsto (fun n => ↑↑x n) Filter.atTop (nhds l) →
                φ x = ∑' (k : ℕ), ↑u' k * ↑↑x k + l₀' * l) →
            u' = u ∧ l₀' = l₀
```

**Proof record:** [[Convergent-Sequences-Dual.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
