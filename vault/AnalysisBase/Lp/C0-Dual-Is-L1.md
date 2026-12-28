---
type: "theorem"
title: "The Dual of $c_0$ Is Isometrically Isomorphic to $\\ell^1$"
summary: "There exists a linear isometric equivalence T : (c₀)* ≃ₗᵢ ℓ¹ representing every continuous linear functional on c₀ as φ(x) = ∑' n, (T φ)_n x_n."
tags: ["lp-spaces", "sequence-spaces", "duality"]
aliases: ["C0-Dual-Is-L1", "Brezis Proposition 11.19"]
lean: ["AnalysisBase.Lp.c0_dual_is_l1"]
challenge: "Challenges.AnalysisBase.Lp.SequenceSpaces"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

There exists a real-linear isometric equivalence

$$T : (c_0)^\star \simeq_{\mathrm{li}} \ell^1$$

from the continuous dual of the Banach space $c_0$ of real sequences vanishing at infinity onto the Banach space $\ell^1$ of absolutely summable real sequences such that for every $\varphi \in (c_0)^\star$ and every $x \in c_0$,

$$\varphi(x) = \sum_{n=0}^{\infty} (T \varphi)_n \, x_n.$$

## Why it matters

Identifying $(c_0)^\star \cong \ell^1$ completes the duality chain $c_0 \hookrightarrow \ell^\infty \cong (\ell^1)^\star \cong (c_0)^{\star\star}$, showing immediately that $c_0$, $\ell^1$, and $\ell^\infty$ are non-reflexive.

## Proof idea

For $u \in \ell^1$, the series $x \mapsto \sum_n u_n x_n$ defines a functional in $(c_0)^\star$ of norm at most $\|u\|_1$. Conversely, for $\varphi \in (c_0)^\star$, evaluating $\varphi$ on the standard basis vectors $e_n \in c_0$ gives a sequence $u_n = \varphi(e_n)$; testing $\varphi$ on finite signed combinations $\sum_{n \in s} \operatorname{sgn}(\varphi(e_n)) e_n$ of unit norm shows $\sum_{n \in s} \lvert u_n \rvert \le \|\varphi\|$, so $u \in \ell^1$ with $\|u\|_1 \le \|\varphi\|$. Since every $x \in c_0$ is the norm limit of its finite truncations $\sum_{k < N} x_k e_k$, the two maps are mutual inverses and preserve norms.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 11, Section 11.3, Proposition 11.19, printed p. 359.
- **Differences:** $c_0$ is represented as Mathlib's `ZeroAtInftyContinuousMap ℕ ℝ` (since `ℕ` has the discrete topology and `cocompact ℕ = atTop`) and $\ell^1$ as `lp (fun _ : ℕ => ℝ) 1`, with sequences indexed by $\mathbb{N}$ starting at $0$.
- **Vacuity check:** Because `T φ ∈ lp (fun _ : ℕ => ℝ) 1` and `x ∈ ZeroAtInftyContinuousMap ℕ ℝ` is bounded, the series `∑' n, T φ n * x n` is absolutely summable (never a degenerate zero of a non-summable `tsum`).

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 11.19, p. 359] exact: the book states, for each $\varphi \in (c_0)^\star$, a unique $u \in \ell^1$ with $\varphi(x) = \sum u_k x_k$ and $\Vert u\Vert_1 = \Vert \varphi\Vert$; ours packages this as a linear isometric equivalence $T$, and indexes sequences from $0$ and not $1$. Anchor: "there exists a unique".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.SequenceSpaces`

**Lean:** `AnalysisBase.Lp.c0_dual_is_l1`, in `AnalysisBase.Lp.SequenceSpaces`

```lean
AnalysisBase.Lp.c0_dual_is_l1 :
  ∃ T,
    ∀ (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) (x : ZeroAtInftyContinuousMap ℕ ℝ),
      φ x = ∑' (n : ℕ), ↑(T φ) n * x n
```

**Proof record:** [[C0-Dual-Is-L1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
