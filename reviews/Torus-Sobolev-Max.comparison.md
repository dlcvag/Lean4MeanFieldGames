Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Sobolev-Max

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Sobolev-Max.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_sobolev_max`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`
- **Fingerprint:** `69ada594f6f06365cd3c09400715fbd1a1c62222b7099e2b8bd0c44a5ae584fa`
- **Source:** Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §4.2.2, Theorem 4.4(iii), pp. 153–155.

## Source Reconstruction

In Evans–Gariepy (2015), §4.2.2, Theorem 4.4(iii) (p. 153), for $1 \le p < \infty$ (the standing Chapter 4 convention in Evans–Gariepy), $f \in W^{1,p}(U)$ implies $f^+, f^-, |f| \in W^{1,p}(U)$ with the corresponding piecewise weak gradients. As a corollary, $\max(u, v) = u + (v - u)^+ = -\min(-u, -v) \in W^{1,p}(U)$ with weak gradient $\partial_i u$ on $\{v \le u\}$ and $\partial_i v$ on $\{u < v\}$ (the two agree a.e. on $\{u = v\}$).

## Proof Sketch (periodic setting and $p = \infty$ under `plan.md` section 14)

On the finite-measure torus $\mathbb{T}^d$, for any $1 \le p \le \infty$, $u, v \in W^{1,p}(\mathbb{T}^d)$ belong to $W^{1,1}(\mathbb{T}^d)$ since $\mu_d(\mathbb{T}^d) = 1 < \infty$. Applying the positive-part / minimum construction at $p = 1$ gives the weak derivative identity $\partial_i \max(u, v) = \mathbf{1}_{v \le u} \partial_i u + \mathbf{1}_{u < v} \partial_i v$ in $L^1(\mu_d)$. Since $|\max(u, v)| \le \max(|u|, |v|)$ and $|\partial_i \max(u, v)| \le \max(|\partial_i u|, |\partial_i v|)$, both value and weak derivatives belong to $L^p(\mu_d)$ for all $1 \le p \le \infty$, including `p = ⊤`.

## Comparison

1. **Resolution of prior objection:** On `repair/p-infinity-top`, the excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges.AnalysisBase.Sobolev.TorusProducts` and `AnalysisBase.Sobolev.TorusProducts`, and the note has been updated to $1 \le p \le \infty$, satisfying the endpoint rule of `plan.md` section 7 / section 14.
2. **Constants, witnesses, vacuity, and junk values:** The existential witness `w : Torus.W1p d p` is uniquely determined by the a.e. value and gradient equalities. On the coincidence set $\{u = v\}$, $\partial_i u = \partial_i v$ a.e., so choosing $\partial_i u$ at ties is canonical up to null sets. Satisfiable by constant functions $u = 0, v = 1$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
3. **Coherence:** No coherence warnings for `Torus-Sobolev-Max`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans–Gariepy §4.2.2 Theorem 4.4(iii), now covering all $1 \le p \le \infty$. |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes both $p = 1$ and $p = \infty$; supplies `W1p` typeclass witness). |
| `(u v : Torus.W1p d p)` | source | Input torus Sobolev functions $u, v \in W^{1,p}(\mathbb{T}^d)$. |
