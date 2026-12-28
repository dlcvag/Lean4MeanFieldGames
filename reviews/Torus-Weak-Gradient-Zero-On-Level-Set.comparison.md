Verdict: PASS

# Audit Comparison: Torus-Weak-Gradient-Zero-On-Level-Set

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Weak-Gradient-Zero-On-Level-Set.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`
- **Fingerprint:** `c1fc65ae13c2c0dfef7cdb9c5527a1f49c213c9c7842e55f2794dbf67a5cc586`
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(iv), p. 153 (proof p. 155).

## Source Reconstruction

In Evans–Gariepy (2015), §4.2.2, Theorem 4.4(iv) (p. 153), for $1 \le p < \infty$ and $f \in W^{1,p}(U)$, $Df = 0$ a.e. on $\{x \in U : f(x) = 0\}$. On the finite-measure torus $\mathbb{T}^d$, for any $1 \le p \le \infty$ (including $p = \infty$), any $u \in W^{1,p}(\mathbb{T}^d)$, and any constant $c \in \mathbb{R}$, $u - c \in W^{1,1}(\mathbb{T}^d)$ has the same weak gradient as $u$, so applying the zero-set theorem to $u - c$ yields $\partial_i u = 0$ a.e. on $\{u = c\}$.

## Comparison

1. **Setting and generalization:** Exact periodic torus analogue (`plan.md section 14`), validly extending to all $1 \le p \le \infty$ (including $p = \infty$) and arbitrary level $c \in \mathbb{R}$ via finite-measure reduction to $W^{1,1}(\mathbb{T}^d)$ and subtracting the constant $c$.
2. **Note vs. Lean:** Exact match. Quantifier order (`c` and `i` fixed before `∀ᵐ x`) matches the Statement and Fidelity verbatim.
3. **Vacuity, junk values, and endpoints:**
   - Both $p = 1$ and $p = \infty$ are included (`[Fact (1 ≤ p)]` with no `p ≠ ⊤`).
   - Almost-everywhere implication is invariant under changing `Lp` representatives on null sets.
   - `d = 0` is handled cleanly (empty `Fin 0`).
4. **Coherence:** No coherence warnings for `Torus-Weak-Gradient-Zero-On-Level-Set`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans–Gariepy §4.2.2 Theorem 4.4(iv) (generalized to include $p = \infty$, plan.md section 14). |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes $p = 1$ and $p = \infty$, supplies `W1p` typeclass witness). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |
| `(c : ℝ)` | ruled | Arbitrary level $c \in \mathbb{R}$ generalizing the zero set $c = 0$ on the finite-measure torus (plan.md section 14; proof sketch above). |
| `(i : Fin d)` | source | Coordinate derivative index $i \in \{0, \ldots, d-1\}$. |
