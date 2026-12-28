# Independent comparison for `FGU-Sobolev-Gradient`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Ferreira, Gomes, and Üçer (2025), for $p \in [1, \infty]$, $u \in W^{1, p}(\mathbb{T}^d)$ with weak gradient $Du$ means $u \in L^p(\mathbb{T}^d)$, each coordinate $(Du)_i$ is the periodic weak partial derivative $\partial_{x_i} u$, and $(Du)_i \in L^p(\mathbb{T}^d)$ for all $i = 1, \dots, d$.

## Five definition checks

1. **Body:** `structure HasSobolevGradient (p : ℝ≥0∞) (u : Field d) (Du : Gradient d) : Prop` has three fields: `function_memLp : MemLpPer p u`, `weak_deriv : ∀ i, HasWeakDerivPer i u (fun x => Du x i)`, and `gradient_memLp : ∀ i, MemLpPer p (fun x => Du x i)`. For $p \in [1, \infty]$, `function_memLp` ensures $u \in L^1(Q)$, so every integration-by-parts integral in `HasWeakDerivPer` is honest and finite.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(p : ℝ≥0∞)`, `(u : Field d)`, and `(Du : Gradient d)`.
3. **Well-definedness independent of representatives:** `MemLpPer` and `HasWeakDerivPer` depend only on `cubeMeasure d`-a.e. equivalence classes of `u` and `Du`. For $p \ge 1$, `Du` is uniquely determined up to a `cubeMeasure d`-null set.
4. **Characterization vs. mere consistency:** Exact characterization of $u \in W^{1, p}(\mathbb{T}^d)$ with periodic weak gradient $Du$ for $p \in [1, \infty]$.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. For $p < 1$, `MemLpPer p u` does not imply `u ∈ L^1(Q)`, so `HasWeakDerivPer` could evaluate `∫` on a non-integrable function (giving `0`); the updated Statement and Fidelity sections explicitly document this and note that every use has $p = \infty$ or $p = \bar\gamma > 1$.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(p : ℝ≥0∞)` | source | Sobolev integrability exponent $p$ ($p = \infty$ or $p = \bar\gamma > 1$ in the paper). |
| `(u : Field d)` | source | Candidate function $u \in W^{1, p}(\mathbb{T}^d)$. |
| `(Du : Gradient d)` | typing | Explicit weak gradient witness $Du$ of $u$. |
| `function_memLp : MemLpPer p u` | source | $u \in L^p(\mathbb{T}^d)$. |
| `weak_deriv : ∀ i, HasWeakDerivPer i u (fun x => Du x i)` | source | Each component $(Du)_i$ is the periodic weak derivative $\partial_{x_i} u$. |
| `gradient_memLp : ∀ i, MemLpPer p (fun x => Du x i)` | source | Each component $(Du)_i \in L^p(\mathbb{T}^d)$. |

## Note vs. Lean check

The updated note accurately describes `HasSobolevGradient` and `HasSobolevGradient.mk`, all three fields, and the $p < 1$ caveat. No discrepancies found.
