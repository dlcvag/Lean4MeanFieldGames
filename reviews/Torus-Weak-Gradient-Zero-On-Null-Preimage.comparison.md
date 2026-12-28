Verdict: PASS

# Audit Comparison: Torus-Weak-Gradient-Zero-On-Null-Preimage

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Weak-Gradient-Zero-On-Null-Preimage.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_null_preimage`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`
- **Fingerprint:** `c7765683ddcf5418c3348dba16035fe133831eeb06787f8b4d2165d1af92adf0`
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(ii), (iv), pp. 153–155.

## Source Reconstruction

In Evans–Gariepy (2015), §4.2.2, Theorem 4.4(ii), (iv) (pp. 153–155), the $C^1$ chain rule and zero-set locality ($Df = 0$ a.e. on $\{f = 0\}$) are proved for $f \in W^{1,p}(U)$. Strengthening zero-set locality to the preimage of any Lebesgue-null set $N \subset \mathbb{R}$ (standard in the proof of the Marcus–Mizel chain rule): enclosing $N$ in decreasing open sets $V_m$ with $\mathcal{L}^1(V_m) \to 0$, approximating $\mathbf{1}_{V_m}$ by continuous functions and applying the $C^1$ chain rule to their primitives shows that $\mathbf{1}_{\bigcap_m V_m}(u) D_i u$ is a weak derivative of $0$, hence $0$ a.e., so $D_i u = 0$ a.e. on $u^{-1}(N)$. On the finite-measure torus $\mathbb{T}^d$, reduction to $W^{1,1}(\mathbb{T}^d)$ extends this immediately to all $1 \le p \le \infty$.

## Comparison

1. **Setting and generalization:** Exact periodic torus strengthening (`plan.md section 14`), validly covering all $1 \le p \le \infty$ (including $p = \infty$) and arbitrary Lebesgue outer-measure-zero sets $N \subset \mathbb{R}$ without requiring measurability of $N$. Fidelity transparently explains that this strengthens Evans–Gariepy Theorem 4.4(iv).
2. **Note vs. Lean:** Exact match. All binders and the almost-everywhere implication match the Statement verbatim.
3. **Vacuity, junk values, and endpoints:**
   - Both $p = 1$ and $p = \infty$ are included (`[Fact (1 ≤ p)]` with no `p ≠ ⊤`).
   - Only `volume N = 0` is assumed (no excess `MeasurableSet N` hypothesis).
   - Almost-everywhere implication is invariant under changing `Lp` representatives on null sets.
   - `d = 0` is handled cleanly (empty `Fin 0`).
4. **Coherence:** No coherence warnings for `Torus-Weak-Gradient-Zero-On-Null-Preimage`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | ruled | Integrability exponent $p$ generalized to $1 \le p \le \infty$ on the torus (plan.md section 14; proof sketch above). |
| `[Fact (1 ≤ p)]` | ruled | Lower exponent bound $1 \le p$ (includes $p = 1$ and $p = \infty$, supplies `W1p` typeclass witness; plan.md section 14). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |
| `{N : Set ℝ}` | ruled | Target set in $\mathbb{R}$ strengthening the zero set $\{0\}$ in Evans–Gariepy Theorem 4.4(iv) (plan.md section 14; proof sketch above). |
| `(hN : volume N = 0)` | ruled | Lebesgue-null hypothesis on $N$ (no excess measurability assumption; plan.md section 14). |
| `(i : Fin d)` | source | Coordinate derivative index $i \in \{0, \ldots, d-1\}$. |
