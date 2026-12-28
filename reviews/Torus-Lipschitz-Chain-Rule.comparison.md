Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Lipschitz-Chain-Rule

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Lipschitz-Chain-Rule.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_lipschitz_chain_rule`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`
- **Fingerprint:** `50b064f0793cc21b2104027c64a1429a06476fa91c791aa4f28dc3d632668542`
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(ii), p. 153 (and finite-measure remark on p. 153).

## Source Reconstruction

In Evans–Gariepy (2015), §4.2.2, Theorem 4.4(ii) (p. 153), for $1 \le p < \infty$ (Evans–Gariepy's standing Chapter 4 convention), $G \in C^1(\mathbb{R})$ with $G' \in L^\infty(\mathbb{R})$ and $G(0) = 0$ (dropped on finite-measure domains by the remark on p. 153), and $u \in W^{1,p}(U)$, we have $G \circ u \in W^{1,p}(U)$ with $D_i(G \circ u) = (G' \circ u) D_i u$.

## Proof Sketch (generalizations under `plan.md` section 14)

1. **Marcus–Mizel generalization to globally Lipschitz $G$:** By Rademacher's theorem, the nondifferentiability set $N$ of $G$ is Lebesgue-null. Subtracting $G(0)$ and approximating $G - G(0)$ by $C^1$ Steklov averages $G_k$ with $|G_k'| \le K$, the $C^1$ chain rule holds for $G_k \circ u$; on $u^{-1}(N)$ the weak gradient $D_i u$ vanishes a.e. (`torus_gradient_eq_zero_on_null_preimage`), while off $u^{-1}(N)$, $G_k'(u) \to G'(u)$ pointwise. Dominated convergence at $p = 1$ gives $G \circ u \in W^{1,1}(\mathbb{T}^d)$ with $D_i(G \circ u) = G'_0(u) D_i u$ a.e.
2. **Inclusion of the $p = \infty$ endpoint on the torus:** Since the torus has finite measure $\mu_d(\mathbb{T}^d) = 1$, $W^{1,p}(\mathbb{T}^d) \subseteq W^{1,1}(\mathbb{T}^d)$ for all $1 \le p \le \infty$. The $p = 1$ case gives the weak derivative identity $D_i(G \circ u) = G'_0(u) D_i u$, and the bounds $|G(u)| \le |G(0)| + K |u|$ and $|G'_0(u) D_i u| \le K |D_i u|$ place both value and weak derivatives in $L^p(\mathbb{T}^d)$ for all $1 \le p \le \infty$, including `p = ⊤`.

## Comparison

1. **Resolution of prior objection:** On `repair/p-infinity-top`, the excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges.AnalysisBase.Sobolev.TorusChainRule` and `AnalysisBase.Sobolev.TorusChainRule`, and the note has been updated accordingly. The theorem now covers all $1 \le p \le \infty$.
2. **Constants, witnesses, vacuity, and junk values:** The existential witness `v : Torus.W1p d p` is uniquely determined by the a.e. value and gradient equalities. The totalized `deriv G` takes the junk value `0` on the Lebesgue-null nondifferentiability set $N$ of $G$, which is harmless because `Torus.gradient i u = 0` a.e. on `u⁻¹(N)`. Satisfiable by any $u \in W^{1,p}(\mathbb{T}^d)$ and $G = \text{id}$ ($K = 1$).
3. **Coherence:** No coherence warnings for `Torus-Lipschitz-Chain-Rule`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans–Gariepy §4.2.2 Theorem 4.4(ii), now covering all $1 \le p \le \infty$. |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes $p = 1$ and $p = \infty$; supplies `W1p` typeclass witness). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |
| `{G : ℝ → ℝ}` | source | Outer scalar function $G$ in the chain rule. |
| `{K : ℝ≥0}` | ruled | Nonnegative Lipschitz constant for the Marcus–Mizel generalization from $C^1$ with bounded derivative to globally Lipschitz $G$ (plan.md section 14; proof sketch above). |
| `(hG : LipschitzWith K G)` | ruled | Global Lipschitz regularity of $G$ (plan.md section 14; proof sketch above). |
