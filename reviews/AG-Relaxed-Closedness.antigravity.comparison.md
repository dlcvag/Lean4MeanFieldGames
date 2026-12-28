# Fidelity audit: `AG-Relaxed-Closedness`

Rechecked on 12 December 2026 against fingerprint `0179e0536f010e802b83c64852f81ee4a8c93a37e8d5db9a5588fe9ec4827dab`: the note prose and the signature of `CrowdCollision.relaxed_closedness` (`MainTheorems.lean:599-604`, `RelaxedClosedness.lean:449-453`) are unchanged since `29a4f66f`. The fingerprint refreshed because the dependency `CrowdCollision.TD2WeakStar` was strengthened in commit `4e90aedcf` to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, making the weak-$*$ conclusion directly equivalent to $(C_0(\Omega; \mathbb{R}^2))^*$ weak-$*$ convergence. Every binder row and verdict remains PASS.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Closedness.md`
- **Lean declaration:** `CrowdCollision.relaxed_closedness` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:599-604`, listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`)
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Lemma 5.1 (`lem:relaxed_dense_closedness`, lines 1177–1231)
- **Fingerprint:** `0179e0536f010e802b83c64852f81ee4a8c93a37e8d5db9a5588fe9ec4827dab` (earlier audit at `29a4f66f`: `b151bf377ef01c8baa33cc1a18dd4a76bd8c8b5ea33662b809511320339cbf38`)

## Premises from the source (before reading Lean)

In Lemma 5.1 (`lem:relaxed_dense_closedness`, lines 1177–1195):
- **Assumptions:** Under Assumptions A2 and A3 (bounded, simply connected Lipschitz domain $\Omega \subset \mathbb{R}^2$ and fixed lifting $\psi_b \in \mathcal{A}$), let $\{\psi_n\}_{n \in \mathbb{N}} \subset \mathcal{B}$ satisfy
  $$\psi_n \to \psi \quad \text{in } W^{1,1}(\Omega), \qquad \sup_n \mathcal{J}[\psi_n] < +\infty.$$
- **Conclusions:**
  1. $\psi \in \mathcal{B}$,
  2. $TD^2\psi_n \stackrel{*}{\rightharpoonup} TD^2\psi$ in $\mathcal{M}(\Omega; \mathbb{R}^2)$ for the **entire** sequence (not merely a subsequence), and
  3. $\mathcal{J}[\psi] \le \liminf_{n \to \infty} \mathcal{J}[\psi_n]$.

## Binder and hypothesis table

`CrowdCollision.relaxed_closedness` uses no project-defined structures or bundles as parameters. It generalizes Lemma 5.1 from A2–A3 to any open set $\Omega \subset \mathbb{R}^2$ and any function $\psi_b : \mathbb{R}^2 \to \mathbb{R}$ (permitted by `plan.md` section 14; proof sketch below).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Lemma 5.1, line 1182). |
| `hΩ : IsOpen Ω` | `ruled (plan.md section 14)` | Standing openness of $\Omega$ (Section 2, line 362), dropping boundedness, connectedness, simple connectivity, and Lipschitz boundary; proof sketch below confirms Lemma 5.1 holds on any open $\Omega$. |
| `ψb : ℝ × ℝ → ℝ` | `ruled (plan.md section 14)` | Reference function $\psi_b$ parameterizing $\mathcal{B}$, dropping Assumption A3 ($\psi_b \in \mathcal{A}$); proof sketch below confirms validity for arbitrary $\psi_b$ (in fact `hψs 0` implies $\psi_b \in W^{1,1}(\Omega)$ automatically). |
| `ψ : ℝ × ℝ → ℝ` | `source` | Limit stream function $\psi$ (line 1182). |
| `ψs : ℕ → ℝ × ℝ → ℝ` | `source` | Sequence $\{\psi_n\}$ (line 1180). |
| `hψs : ∀ n, ψs n ∈ classB Ω ψb` | `source` | $\{\psi_n\} \subset \mathcal{B}$ (line 1180). |
| `hconv : TendstoW11 Ω ψs ψ` | `source` | Strong convergence $\psi_n \to \psi$ in $W^{1,1}(\Omega)$ (line 1182; audited in `AG-W11-Convergence`). |
| `hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, energyB Ω (ψs n) ≤ M` | `source` | Uniform finite energy bound $\sup_n \mathcal{J}[\psi_n] < +\infty$ (line 1184); in `ENNReal`, `∃ M < ⊤, ∀ n, f n ≤ M` is strictly equivalent to `⨆ n, f n < ⊤`. |

### Proof sketch for the open-set and arbitrary-$\psi_b$ generality (`plan.md` section 14)

1. **Trace/boundary closure ($\psi - \psi_b \in W^{1,1}_0(\Omega)$):** From `hψs n`, $\psi_n - \psi_b \in W^{1,1}_0(\Omega)$ (the $W^{1,1}(\Omega)$-closure of $C_c^\infty(\Omega)$, `MemW110`). From `hconv`, $\psi_n \to \psi$ in $W^{1,1}(\Omega)$ and $\psi \in W^{1,1}(\Omega)$. From `hψs 0`, $\psi_0 \in W^{1,1}(\Omega)$ and $\psi_0 - \psi_b \in W^{1,1}_0(\Omega) \subset W^{1,1}(\Omega)$, hence $\psi_b \in W^{1,1}(\Omega)$ automatically; therefore $(\psi_n - \psi_b) - (\psi - \psi_b) = \psi_n - \psi \to 0$ in $W^{1,1}(\Omega)$. A diagonal sequence of test functions $\varphi_n \in C_c^\infty(\Omega)$ approximating $\psi_n - \psi_b$ converges to $\psi - \psi_b$ in $W^{1,1}(\Omega)$, giving `MemW110 Ω (ψ - ψb)`.
2. **Lower semicontinuity and finite variation ($\psi \in \mathcal{B}$):** For any $\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2)$ with $|\Phi| \le 1$, strong $L^1(\Omega)$ convergence $\psi_n \to \psi$ gives $\langle TD^2\psi_n, \Phi \rangle \to \langle TD^2\psi, \Phi \rangle$. Since $\operatorname{ofReal}(\langle TD^2\psi_n, \Phi \rangle) \le |TD^2\psi_n|(\Omega)$, taking $\liminf$ in `ENNReal` and then the supremum over admissible $\Phi$ gives $|TD^2\psi|(\Omega) \le \liminf_n |TD^2\psi_n|(\Omega) \le \pi M < \infty$, hence $\psi \in \mathcal{B}$ and $\mathcal{J}[\psi] \le \liminf_n \mathcal{J}[\psi_n]$.
3. **Whole-sequence weak-$*$ convergence:** By `representsTD2_iff`, each $\psi_n$ and $\psi$ have unique representing measures $\mu_n, \mu$ on $\Omega$ with $|\mu_n|(\mathbb{R}^2) \le \pi M < \infty$. On any open $\Omega \subset \mathbb{R}^2$, $C_0(\Omega; \mathbb{R}^2)$ is separable, so every subsequence of $\{\mu_n\}$ has a further subsequence converging weak-$*$ in $(C_0(\Omega; \mathbb{R}^2))^*$. Convergence on $C_c^\infty(\Omega; \mathbb{R}^2)$ (from $\psi_n \to \psi$ in $L^1$) uniquely identifies every subsequential limit with $\mu$, so the whole sequence converges weak-$*$ to $\mu$ against $C_0(\Omega; \mathbb{R}^2)$ (and hence also against $C_c(\Omega; \mathbb{R}^2)$).

## Constants and witness dependencies

- No external constants appear in the conclusion.
- Inside `TD2WeakStar Ω ψs ψ`, the existentially quantified representing measures `μs n` and `μ` are uniquely determined by `Ω`, `ψs n`, and `ψ` (by `representsTD2_iff`), matching the source.

## Comparison checks

- **Source against note:** Faithful and strictly stronger than the paper's Lemma 5.1 (dropping boundedness, connectedness, simple connectivity, Lipschitz boundary, and A3 on $\psi_b$). All three conclusions of Lemma 5.1 are present, including whole-sequence convergence.
- **Note on `TD2WeakStar` dependency:** Commit `4e90aedcf` strengthened `TD2WeakStar` (now audited PASS in `AG-TD2-Weak-Star`) to include the uniform total variation bound `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)`, so `TD2WeakStar Ω ψs ψ` is directly equivalent to weak-$*$ convergence in $(C_0(\Omega; \mathbb{R}^2))^*$ and `relaxed_closedness` carries the full mathematical strength of Lemma 5.1.
- **Note against Lean:** Exact match between prose Statement and `MainTheorems.lean:599-604`.
- **Vacuity and junk values:** Non-vacuous (e.g., $\Omega = (0, 1)^2$, $\psi_b = \psi = \psi_n = 0$, $M = 0$). Both `hψs` and `hconv` enforce $W^{1,1}(\Omega)$ membership, so no junk integrals occur; `liminf` is evaluated in the complete lattice `ENNReal`.
- **Readability and weak targets:** Clear, exact, and proves the full Lemma 5.1.
- **Challenge configuration:** `CrowdCollision.relaxed_closedness` is listed in `MainTheorems.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1328 notes, 0 problems` with zero mechanical warnings for `AG-Relaxed-Closedness` (no zero-argument `Prop` definitions in its closure).
