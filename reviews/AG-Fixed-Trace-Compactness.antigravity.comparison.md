Verdict: PASS

# Audit comparison: `AG-Fixed-Trace-Compactness`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Fixed-Trace-Compactness.md`
- **Lean declaration:** `CrowdCollision.fixedTrace_compactness`
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:505-512`)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, authors' revision of 21 December 2026, claim `cl:fixed_trace_compactness` (lines 954–962, logged in `docs/SPEC_CHANGES.md`)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Claim `cl:fixed_trace_compactness` (lines 954–962 of the 21 December 2026 revision, logged in `docs/SPEC_CHANGES.md`) states that on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, if $(u_n) \subset W^{1,1}(\Omega)$ is a sequence with a common trace ($u_n - u_m \in W^{1,1}_0(\Omega)$ for all $n, m$), $TD^2 u_n \in \mathcal{M}(\Omega; \mathbb{R}^2)$, and $\sup_n (\|D u_n\|_{L^1(\Omega)} + |TD^2 u_n|(\Omega)) < \infty$, then $(u_n)$ admits a subsequence converging strongly in $W^{1,1}(\Omega)$.

## Lean statement

```lean
theorem fixedTrace_compactness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {us : ℕ → ℝ × ℝ → ℝ} (hu : ∀ n, MemW11 Ω (us n))
    (htr : ∀ n m, MemW110 Ω (fun p => us n p - us m p)) {M : ENNReal} (hM : M < ⊤)
    (hT : ∀ n, TD2Variation Ω (us n) ≤ M) {C : ℝ}
    (hg : ∀ n, ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω (us n) g₁ g₂ ∧
      ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, TendstoW11 Ω (fun n => us (φ n)) u
```

## Proof sketch for rulings and generalization

1. **Source claim (`ruled (docs/SPEC_CHANGES.md, 21 Dec 2026)`):** The sequence of rotated gradients $v_n = D^\perp u_n = (\partial_y u_n, -\partial_x u_n)$ lies in $L^1(\Omega; \mathbb{R}^2)$ with $\|v_n\|_{L^1} = \|D u_n\|_{L^1} \le C$. By the BD norm identity (`bdNorm_perpGrad`), its symmetric-gradient variation satisfies $|E(v_n)|(\Omega) = \frac{1}{\sqrt{2}} |TD^2 u_n|(\Omega) \le M/\sqrt{2} < \infty$, so $(v_n)$ is bounded in $BD(\Omega)$. Because $\Omega$ is a bounded open set with Lipschitz boundary, the compact embedding $BD(\Omega) \hookrightarrow\hookrightarrow L^1(\Omega; \mathbb{R}^2)$ yields a strictly increasing subsequence $\varphi$ such that $v_{\varphi(n)}$ (hence $D u_{\varphi(n)}$) converges strongly in $L^1(\Omega; \mathbb{R}^2)$. Since $u_{\varphi(n)} - u_{\varphi(m)} \in W^{1,1}_0(\Omega)$, Poincaré's inequality on the bounded open set $\Omega$ gives $\|u_{\varphi(n)} - u_{\varphi(m)}\|_{L^1(\Omega)} \le C_P \|D u_{\varphi(n)} - D u_{\varphi(m)}\|_{L^1(\Omega)}$, so $(u_{\varphi(n)})$ is Cauchy in $W^{1,1}(\Omega)$ and therefore converges in $W^{1,1}(\Omega)$ to some $u$.
2. **Connectedness dropped (`ruled (plan.md section 14)`):** Both the compact embedding $BD(\Omega) \hookrightarrow\hookrightarrow L^1(\Omega; \mathbb{R}^2)$ on bounded open sets with Lipschitz boundary and Poincaré's inequality on $W^{1,1}_0(\Omega)$ on any bounded open set hold without connectedness (indeed, Poincaré on $W^{1,1}_0(\Omega)$ holds by extending by zero to a bounding box, and a bounded Lipschitz open set is a finite union of connected bounded Lipschitz components). Hence dropping connectedness from "domain" is true.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Planar domain $\Omega \subset \mathbb{R}^2$ from `cl:fixed_trace_compactness` (21 Dec 2026 revision); connectedness dropped per `plan.md section 14` |
| `(hΩ : IsOpen Ω)` | ruled (plan.md section 14) | Openness of $\Omega$ (weakens "domain" by omitting connectedness; verified true by proof sketch 2) |
| `(hb : Bornology.IsBounded Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Boundedness of $\Omega$ from `cl:fixed_trace_compactness` |
| `(hL : HasLipschitzBoundary Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Lipschitz boundary from `cl:fixed_trace_compactness` |
| `{us : ℕ → ℝ × ℝ → ℝ}` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Sequence $(u_n)$ |
| `(hu : ∀ n, MemW11 Ω (us n))` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | $u_n \in W^{1,1}(\Omega)$ |
| `(htr : ∀ n m, MemW110 Ω (fun p => us n p - us m p))` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Common trace $u_n - u_m \in W^{1,1}_0(\Omega)$ |
| `{M : ENNReal}`, `(hM : M < ⊤)`, `(hT : ∀ n, TD2Variation Ω (us n) ≤ M)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Uniform finite bound on $\mathrm{TD}^2$-variation (`M < ⊤` corresponds to $TD^2 u_n \in \mathcal{M}(\Omega; \mathbb{R}^2)$ by `representsTD2_iff`) |
| `{C : ℝ}`, `(hg : ∀ n, ∃ g₁ g₂, ...)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Uniform bound $C$ on $\|Du_n\|_{L^1(\Omega)}$ for an integrable weak gradient $(g_1, g_2)$ of $u_n$; together with `hT` this is equivalent to a uniform bound on $\|Du_n\|_{L^1} + |TD^2 u_n|(\Omega)$ |
| Conclusion | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Existence of a strictly monotone subsequence converging strongly in $W^{1,1}(\Omega)$ (`TendstoW11`) |

## Vacuity, junk values, and readability

- **Vacuity:** Not vacuous; applies to every bounded open Lipschitz set and every bounded-in-`W^{1,1}`+`TD2Variation` sequence sharing a trace.
- **Junk values:** Weak gradients are explicitly required to be integrable on $\Omega$, so the Bochner integral of $\sqrt{g_1^2 + g_2^2}$ is genuine and nonnegative (and `hT` uses `ENNReal`, with `M < ⊤` excluding infinity). Note that `TendstoW11` concludes convergence to some $u$ (and by completeness of $W^{1,1}$ the limit lies in $W^{1,1}(\Omega)$).
- **Note vs Lean:** Exact match with `vault/Papers/AshrafyanGomes2026/AG-Fixed-Trace-Compactness.md` and `Challenges.Papers.AshrafyanGomes2026.Supplementary`.
- **Readability / conventions:** Clear and idiomatic; cleanly factors the shared compactness step.
