# Fidelity audit: `AG-Coercivity`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.dense_coercivity` (`MainTheorems.lean:418-439`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the previously audited `kernelProj_isProjection` (item 1) and `coercivity` (items 2–3) verbatim as one conjunction, completing all of Proposition 4.4.
Rechecked on 20 December 2026; the statement is unchanged (Fidelity now points to `[[AG-Kernel-Projection-Properties]]` for the projection assertion of Proposition 4.4).

Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Coercivity.md`
- **Lean declaration:** `CrowdCollision.dense_coercivity` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:418-439`, listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`)
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Proposition 4.4 (`prop:dense_coercivity`, lines 944–982; equations `eq:dense_zero_trace_coercivity` and `eq:dense_coercivity`)
- **Fingerprint:** `97956bc8961b40048351d74cbcc20b72248a2c8c166a1dc5fc316e443596c8ab`

## Premises from the source (before reading Lean)

In Proposition 4.4 (`prop:dense_coercivity`, lines 944–982):
- **Domain hypotheses:** $\Omega \subset \mathbb{R}^2$ is a bounded, connected, Lipschitz domain (standing convention from Section 2, line 362: open and connected; note that simple connectivity is **not** assumed here).
- **Operator:** $P_0$ is defined by equation `eq:dense_kernel_projection` (lines 948–958; audited in `AG-Kernel-Projection`).
- **Conclusions:**
  1. $P_0 : W^{1,1}(\Omega) \to \mathcal{K}_0$ is a continuous linear projection.
  2. There exists $C_0 > 0$, depending **only on $\Omega$**, such that for every $u \in W^{1,1}_0(\Omega)$ with $TD^2 u \in \mathcal{M}(\Omega; \mathbb{R}^2)$,
     $$\|u - P_0 u\|_{W^{1,1}(\Omega)} \le C_0 |TD^2 u|(\Omega).$$
  3. For every fixed $\psi_b \in W^{1,1}(\Omega)$ with $TD^2 \psi_b \in L^1(\Omega; \mathbb{R}^2)$, there exists $C > 0$, depending **only on $\Omega$ and $\psi_b$**, such that for every $\psi \in W^{1,1}(\Omega)$ with $TD^2 \psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ and $\psi - \psi_b \in W^{1,1}_0(\Omega)$,
     $$\|\psi - P_0 \psi\|_{W^{1,1}(\Omega)} \le C\bigl(1 + |TD^2 \psi|(\Omega)\bigr).$$

## Binder and hypothesis table

`CrowdCollision.dense_coercivity` uses no project-defined structures or bundles as parameters. Every outer and inner binder/hypothesis (items 1, 2, 3):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 4.4, line 946). |
| `hΩ : IsOpen Ω` | `standing` | "Domain" in Section 2 (line 362) and Proposition 4.4 (line 947) means an open connected subset of $\mathbb{R}^2$. |
| `hb : Bornology.IsBounded Ω` | `source` | Boundedness of $\Omega$ (line 946). |
| `hc : IsConnected Ω` | `source` | Connectedness of $\Omega$ (line 946). |
| `hL : HasLipschitzBoundary Ω` | `source` | Lipschitz boundary of $\Omega$ (lines 946–947; audited in `AG-Lipschitz-Boundary`). Note that simple connectivity is properly not assumed. |
| `u v : ℝ × ℝ → ℝ`, `IntegrableOn u Ω`, `IntegrableOn v Ω`, `a b : ℝ` (item 1, linearity) | `source` | Linearity of `P₀` on `L¹(Ω) ⊇ W^{1,1}(Ω)` (line 961). |
| `u : ℝ × ℝ → ℝ` (item 1, range) | `source` | `P₀ u ∈ 𝒦₀` for every `u` (line 961). |
| `q ∈ zeroTraceKernel Ω` (item 1, projection) | `source` | `P₀ q = q` a.e. on `Ω` for every `q ∈ 𝒦₀` (line 961). |
| `u : ℝ × ℝ → ℝ`, `IntegrableOn u Ω`, `g₁ g₂ : ℝ × ℝ → ℝ`, `IntegrableOn g₁ Ω`, `IntegrableOn g₂ Ω`, `HasWeakGrad Ω (kernelProj Ω u) g₁ g₂` (item 1, continuity) | `source` | `L¹ → W^{1,1}` continuity bound (line 961), strictly stronger than `W^{1,1} → W^{1,1}` continuity; `g₁, g₂` quantify explicitly over integrable weak gradients without `Classical.choose`. |
| `u : ℝ × ℝ → ℝ`, `MemW110 Ω u`, `TD2Variation Ω u < ⊤` (item 2) | `source` | Quantifies over $u \in W^{1,1}_0(\Omega)$ with $TD^2 u \in \mathcal{M}(\Omega; \mathbb{R}^2)$ (lines 968–969), using the package's `MemW110` closure convention (owner ruling of 29 November 2026) and finite variation `TD2Variation Ω u < ⊤`. |
| `g₁ g₂ : ℝ × ℝ → ℝ`, `IntegrableOn g₁ Ω`, `IntegrableOn g₂ Ω`, `HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂` (item 2) | `typing` | Explicit integrable weak gradient $D(u - P_0 u)$ used to state the $W^{1,1}(\Omega)$ norm without `Classical.choose`; since $u \in W^{1,1}_0(\Omega)$ and $P_0 u$ is a smooth polynomial on bounded $\Omega$, an integrable weak gradient always exists and is unique a.e. on open $\Omega$. |
| `ψb : ℝ × ℝ → ℝ`, `MemW11 Ω ψb`, `∃ g₁ g₂, HasTD2Density Ω ψb g₁ g₂` (item 3) | `source` | Fixed lifting $\psi_b \in W^{1,1}(\Omega)$ with $TD^2 \psi_b \in L^1(\Omega; \mathbb{R}^2)$ (lines 971–972). |
| `ψ : ℝ × ℝ → ℝ`, `MemW11 Ω ψ`, `TD2Variation Ω ψ < ⊤`, `MemW110 Ω (fun p => ψ p - ψb p)` (item 3) | `source` | Competitor $\psi \in W^{1,1}(\Omega)$ with $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ and $\psi - \psi_b \in W^{1,1}_0(\Omega)$ (lines 979–981). |
| `g₁ g₂ : ℝ × ℝ → ℝ`, `IntegrableOn g₁ Ω`, `IntegrableOn g₂ Ω`, `HasWeakGrad Ω (fun p => ψ p - kernelProj Ω ψ p) g₁ g₂` (item 3) | `typing` | Explicit integrable weak gradient $D(\psi - P_0 \psi)$ without `Classical.choose`; exists and is unique a.e. on open $\Omega$. |

## Constants and witness dependencies

- In item 1, `∃ C : ℝ, 0 < C ∧ ∀ u, ...` places `C` outside `∀ u, g₁, g₂`, so `C` depends **only on $\Omega$**.
- In item 2, `∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u, ...` places `C₀` outside the universal quantifier over `u`, `(g₁, g₂)`, and `ψb`. Thus `C₀ > 0` depends **only on $\Omega$**, matching line 963 verbatim.
- In item 3, `∀ ψb, ... → ∃ C : ℝ, 0 < C ∧ ∀ ψ, ...` places `C` inside `∀ ψb` and outside `∀ ψ, g₁, g₂`. Thus `C > 0` depends **only on $\Omega$ and $\psi_b$**, matching lines 973–974 verbatim.

## Comparison checks

- **Source against note:** Faithful to all three assertions of Proposition 4.4 (`P₀` continuous linear projection onto `𝒦₀`, `eq:dense_zero_trace_coercivity`, and `eq:dense_coercivity`) with no restricted domain or function class.
- **Note against Lean:** Exact match between the note's Statement and `CrowdCollision.dense_coercivity` (`MainTheorems.lean:418-439`, proved in `Headline.lean` from `kernelProj_isProjection` and `coercivity`). The Euclidean gradient norm `√(g₁ p ^ 2 + g₂ p ^ 2)` matches the paper's $W^{1,1}(\Omega)$ norm, and `(TD2Variation Ω u).toReal` matches $|TD^2 u|(\Omega)$ exactly because `TD2Variation Ω u < ⊤` is assumed.
- **Vacuity and junk values:** Non-vacuous (satisfied on disks, squares, and annular sectors with $u = 0$, $u = q_0$, $\psi_b = 0$, etc.). No junk integrals can occur: `MemW110 Ω u` / `MemW11 Ω ψ` give integrability of `u` and `ψ` on `Ω`, `kernelProj Ω u` is either `0` or a bounded quadratic polynomial on bounded `Ω` (hence integrable), and `g₁, g₂` are explicitly `IntegrableOn` on `Ω`, so `|·| + √(g₁^2 + g₂^2)` is genuinely integrable on `Ω`. Likewise, `TD2Variation < ⊤` prevents `ENNReal.toReal ⊤ = 0` truncation, and quantifying universally over `(g₁, g₂)` is non-vacuous because `u - P₀ u` and `ψ - P₀ ψ` always belong to $W^{1,1}(\Omega)$ on bounded open $\Omega$.
- **Readability and weak targets:** Clear, readable, and states all three parts of Proposition 4.4 directly (not a weak substitute).
- **Challenge configuration:** `CrowdCollision.dense_coercivity` is listed in `MainTheorems.json` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1859 notes, 0 problems` with zero mechanical warnings for `AG-Coercivity` (no zero-argument `Prop` definitions in its closure).
