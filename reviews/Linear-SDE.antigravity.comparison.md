Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Example 5.1.3 (printed pp. 68–69), (5.1.9)–(5.1.12):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ (standing convention from p. 15: continuous version, hence jointly measurable and a.s. continuous paths).
- For the 2-dimensional circuit equation $dX(t) = A X(t)\,dt + H(t)\,dt + K\,dB_t$ (5.1.9)–(5.1.10), with deterministic $H(t)$ and constant matrix $A$ and vector $K$, applying the multidimensional Itô formula to $g(t, x) = \exp(-At) x$ yields
  $$\exp(-At) X(t) - X(0) = \int_0^t \exp(-As) H(s)\,ds + \int_0^t \exp(-As) K\,dB_s,$$
  and integration by parts (Theorem 4.1.5) gives (5.1.12):
  $$X(t) = \exp(At) \Bigl[X(0) + \exp(-At) K B_t + \int_0^t \exp(-As) [H(s) + A K B_s]\,ds\Bigr].$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Linear-SDE.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/LinearSDE.lean` (`linear_sde_exp_neg_ae_eq`, `linear_sde_ae_eq`)
- **Generalization from $n = 2$ to arbitrary $n$, $A$, $H$, $K$ (proof sketch):** For any $n \in \mathbb{N}$, $A \in \mathbb{R}^{n \times n}$, deterministic $H : \mathbb{R}_{\ge 0} \to \mathbb{R}^n$, and $K \in \mathbb{R}^n$, the map $g(t, x) = \exp(-At) x$ is smooth on $[0, \infty) \times \mathbb{R}^n$ with $\partial_t g = -\exp(-At) A x$, $\partial_i g = \exp(-At) e_i$, and $\partial_{ij} g = 0$. The general Itô formula (`Ito-Formula-Multidim`) applied to $g(t, X_t)$ gives drift $-\exp(-At) A X_t + \exp(-At)(A X_t + H(t)) = \exp(-At) H(t)$ and diffusion $\exp(-At) K$, with $Y_0 = X_0$, yielding `linear_sde_exp_neg_ae_eq`. Integration by parts (`Ito-Integration-By-Parts`) on the smooth deterministic function $s \mapsto \exp(-As) K$ gives $\int_0^t \exp(-As) K\,dB_s = \exp(-At) K B_t + \int_0^t \exp(-As) A K B_s\,ds$. Crucially, `H` needs no separate measurability or integrability hypothesis: because $X$ has `hX : IsItoProcessMultidim` with drift $A X + H$, each $s \mapsto (A X_s(\omega))_i + H_i(s)$ is measurable and integrable on $[0, t]$ for a.e. $\omega$; since $X$ is a.s. continuous (`hXc`), $s \mapsto (A X_s(\omega))_i$ is continuous (hence measurable and bounded on $[0, t]$) a.s., so subtracting gives measurability and integrability of $H_i$ on $[0, t]$ (and since $H$ is deterministic, this holds everywhere). Multiplying by $\exp(At)$ gives `linear_sde_ae_eq`.
- **No junk values:** As verified above, both `H` and $B$ are integrable on `timeVolume 0 t` a.s., and `s ↦ exp(-s • A) K` is smooth and deterministic (hence in `itoClassW`), so no integral takes a junk value.
- **Witnesses and dependencies:** No existential witness. Note the generated `## Formal status` block displays only the first theorem; the frontmatter `lean:` list and challenge file contain both.

## Table of binders and hypotheses

Applies to both `linear_sde_exp_neg_ae_eq` and `linear_sde_ae_eq`:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{n : ℕ}` | ruled (plan.md section 14) | Generalizes $n = 2$ (circuit (5.1.10)) to any dimension $n$; verified by proof sketch above. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianMotion`). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | 1-dimensional filtered pre-Brownian motion started at $0$. |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (Øksendal's p. 15 convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Almost surely continuous paths of $B$ (Øksendal's p. 15 convention). |
| `(A : Matrix (Fin n) (Fin n) ℝ)` | ruled (plan.md section 14) | Generalizes the circuit matrix $A$ of (5.1.10) to any real $n \times n$ matrix; verified by proof sketch above. |
| `(H : ℝ≥0 → Fin n → ℝ)` | ruled (plan.md section 14) | Generalizes the deterministic forcing $H(t)$ of (5.1.10); verified by proof sketch above (integrability follows from `hX` and `hXc`). |
| `(K : Fin n → ℝ)` | ruled (plan.md section 14) | Generalizes the constant noise vector $K$ of (5.1.10); verified by proof sketch above. |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | Solution process $X(t)$. |
| `(hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, A i j * X t ω j + H t i) (fun i _ _ _ ↦ K i) B ℱ P)` | source | Equation (5.1.9): $dX = (AX + H)\,dt + K\,dB_t$. |
| `(hXm : Measurable (Function.uncurry X))` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Joint measurability of $X$ (needed for `Ito-Formula-Multidim`). |
| `(hXa : Adapted ℱ X)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Adaptedness of $X$. |
| `(hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Almost surely continuous paths of $X$ (Øksendal's p. 33 convention). |
| `(t : ℝ≥0)` | source | Time $t \ge 0$. |
| `(i : Fin n)` | source | Coordinate index $i$. |

### Fields of `IsFilteredPreBrownianMotion B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianMotion : IsPreBrownianMotion B 0 P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increment $B_t - B_s$ is independent of $\mathcal{F}_s$. |

### Fields of `IsItoProcessMultidim`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `mem_itoClassW : ∀ i j T, v i j ∈ itoClassW ℱ P 0 T` | source | Constant diffusion $K_i$ lies in $\mathcal{W}_{\mathcal{H}}$. |
| `measurable_drift : ∀ i, Measurable (Function.uncurry (u i))` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026; docs/STOCHASTIC_PLAN.md, ST3) | Joint measurability of $(AX + H)_i$. |
| `adapted_drift : ∀ i, Adapted ℱ (u i)` | source | Adaptedness of $(AX + H)_i$. |
| `ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞` | source | Condition (4.1.5) for $(AX + H)_i$. |
| `ae_eq : ∀ i t, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ X 0 ω i + ∫ s, ... + ∑ j, itoIntegralW ...` | source | Integrated form of (5.1.9). |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
