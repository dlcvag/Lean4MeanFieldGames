Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Sobolev-Bounded-Product

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Sobolev-Bounded-Product.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_sobolev_bounded_product`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`
- **Fingerprint:** `825746840e544e22620a05772cd3fc03aefc812be26d10c7a326a6de9f808a6e`
- **Sources:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(i), p. 153; Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §9.1, Proposition 9.4, p. 269.

## Source Reconstruction

In Brezis (2011), §9.1, Proposition 9.4 (p. 269), for all $1 \le p \le \infty$ (including both $p = 1$ and $p = \infty$), if $u, v \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$, then $uv \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$ and $\partial_i(uv) = u \partial_i v + v \partial_i u$ a.e. Evans–Gariepy §4.2.2 Theorem 4.4(i) states the same product rule under its Chapter 4 standing convention $1 \le p < \infty$.

## Proof Sketch (periodic setting under `plan.md` section 14)

On the finite-measure torus $\mathbb{T}^d$, for any $1 \le p \le \infty$, $u, v \in W^{1,p}(\mathbb{T}^d) \cap L^\infty(\mathbb{T}^d)$ belong to $W^{1,1}(\mathbb{T}^d) \cap L^\infty(\mathbb{T}^d)$ since $\mu_d(\mathbb{T}^d) = 1 < \infty$. Mollifying $v$ by smooth periodic convolutions bounded by $\|v\|_{L^\infty}$ and applying the smooth-multiplier Leibniz rule gives the weak derivative identity $\partial_i(uv) = u \partial_i v + v \partial_i u$ in $L^1(\mu_d)$. Since $u, v \in L^\infty(\mu_d)$ and $\partial_i u, \partial_i v \in L^p(\mu_d)$, both $uv$ and $u \partial_i v + v \partial_i u$ belong to $L^p(\mu_d)$ (and $uv \in L^\infty(\mu_d)$), yielding $w \in W^{1,p}(\mathbb{T}^d) \cap L^\infty(\mathbb{T}^d)$ for all $1 \le p \le \infty$, including `p = ⊤`.

## Comparison

1. **Resolution of prior objection:** On `repair/p-infinity-top`, the excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges.AnalysisBase.Sobolev.TorusProducts` and `AnalysisBase.Sobolev.TorusProducts`, and the note has been updated to $1 \le p \le \infty$, matching Brezis Proposition 9.4 and the endpoint rule of `plan.md` section 7 / section 14.
2. **Constants, witnesses, vacuity, and junk values:** The existential witness `w : Torus.W1p d p` is uniquely determined by the a.e. value and gradient equalities. Satisfiable by constant functions $u = v = 1$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
3. **Coherence:** No coherence warnings for `Torus-Sobolev-Bounded-Product`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Brezis Proposition 9.4 ($1 \le p \le \infty$) and Evans–Gariepy Theorem 4.4(i). |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes both $p = 1$ and $p = \infty$; supplies `W1p` typeclass witness). |
| `(u v : Torus.W1p d p)` | source | Input torus Sobolev functions $u, v \in W^{1,p}(\mathbb{T}^d)$. |
| `(hu : MemLp (Torus.value u) ⊤ (torusMeasure d))` | source | $u \in L^\infty(\mathbb{T}^d)$ hypothesis in Brezis Proposition 9.4 and Evans–Gariepy Theorem 4.4(i). |
| `(hv : MemLp (Torus.value v) ⊤ (torusMeasure d))` | source | $v \in L^\infty(\mathbb{T}^d)$ hypothesis in Brezis Proposition 9.4 and Evans–Gariepy Theorem 4.4(i). |
