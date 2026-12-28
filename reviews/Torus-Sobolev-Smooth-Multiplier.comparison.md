Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Sobolev-Smooth-Multiplier

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Sobolev-Smooth-Multiplier.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`
- **Fingerprint:** `018c8f671283f2138f6f63933bc1e69a0fad7b72cf202716627b25eac5320eaf`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.2.3, Theorem 1(iv), p. 261.

## Source Reconstruction

In Evans (2010), §5.2.3, Theorem 1(iv) (p. 261), for all $1 \le p \le \infty$ (explicitly including $p = \infty$), $u \in W^{k,p}(U)$, and $\zeta \in C^\infty_c(U)$, we have $\zeta u \in W^{k,p}(U)$ and the weak Leibniz rule holds.

## Proof Sketch (periodic setting under `plan.md` section 14)

On the compact unit torus $\mathbb{T}^d$, for any smooth periodic function $\varphi$ (`SmoothPeriodic d`) and any $u \in W^{1,p}(\mathbb{T}^d)$ with $1 \le p \le \infty$, $\varphi$ and its classical partial derivatives $\partial_i \varphi$ are bounded on $\mathbb{T}^d$, so $\varphi u$ and $\varphi \partial_i u + u \partial_i \varphi$ belong to $L^p(\mu_d)$ (including $p = \infty$). Testing the weak derivative of $u$ against $\varphi \psi$ for an arbitrary smooth periodic test $\psi$ and applying the classical product rule gives the weak derivative identity directly.

## Comparison

1. **Resolution of prior objection:** On `repair/p-infinity-top`, the excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges.AnalysisBase.Sobolev.TorusProducts` and `AnalysisBase.Sobolev.TorusProducts`, and the note has been updated to $1 \le p \le \infty$, matching Evans §5.2.3 Theorem 1(iv) and the endpoint rule of `plan.md` section 7 / section 14.
2. **Constants, witnesses, vacuity, and junk values:** The existential witness `w : Torus.W1p d p` is uniquely determined by the a.e. value and gradient equalities. Bundled smoothness of `φ : SmoothPeriodic d` guarantees that `φ.derivToTorus i` is a genuine classical derivative. Satisfiable by constant $u = 1$ and $\varphi = 1$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
3. **Coherence:** No coherence warnings for `Torus-Sobolev-Smooth-Multiplier`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans §5.2.3 Theorem 1(iv) ($1 \le p \le \infty$). |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes both $p = 1$ and $p = \infty$; supplies `W1p` typeclass witness). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |
| `(φ : SmoothPeriodic d)` | source | Smooth periodic multiplier on the torus (periodic analogue of $\zeta \in C^\infty_c(U)$ in Evans §5.2.3 Theorem 1(iv)). |
