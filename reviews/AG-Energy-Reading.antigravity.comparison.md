# Fidelity audit: `AG-Energy-Reading`

Verdict: PASS

Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Energy-Reading.md`
- **Lean declarations:** `CrowdCollision.energyB_eq_energyA`, `CrowdCollision.representsTD2_iff` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:579-590`, both listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`)
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 5.1 (`eq:XT_definition`, lines 1102–1122; energy extension display, lines 1161–1170; dual characterization of total variation in Lemma 5.1 proof, lines 1222–1229)
- **Fingerprint:** `91db2ebbc88a6c59f0510625ab0622b764f6193d68a7e7d2ff3a7eb7da0094b9`

## Premises from the source (before reading Lean)

In Section 5.1 of the paper:
1. **Extension of $J$ to $\mathcal{J}$ (lines 1161–1170):** For a domain $\Omega \subset \mathbb{R}^2$ and lifting $\psi_b$, if $\psi \in \mathcal{A}$ (so $\psi \in W^{1,1}(\Omega)$, $TD^2\psi \in L^1(\Omega; \mathbb{R}^2)$, and $\psi - \psi_b \in W^{1,1}_0(\Omega)$), then $TD^2\psi$ is absolutely continuous with respect to $\mathcal{L}^2$ and
   $$\mathcal{J}[\psi] = \frac{1}{\pi}\int_\Omega |TD^2\psi|\,dx\,dy = J[\psi].$$
2. **Equivalence of finite variation and representing vector measure (lines 1102–1122 and 1222–1229):** For $\psi \in W^{1,1}(\Omega)$, $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ means there exists a (unique) finite $\mathbb{R}^2$-valued Radon measure $\mu$ on $\Omega$ representing the distributional pairing $\langle TD^2\psi, \Phi \rangle$ for all $\Phi \in C_c^\infty(\Omega; \mathbb{R}^2)$, and by Riesz representation / dual characterization of total variation, this holds if and only if the supremum $|TD^2\psi|(\Omega) = \sup\{\langle TD^2\psi, \Phi \rangle : \Phi \in C_c^\infty(\Omega; \mathbb{R}^2), \, |\Phi| \le 1\}$ is finite, in which case $|\mu|(\Omega) = |TD^2\psi|(\Omega)$.
- Note: Integrability (at least local integrability) of $\psi$ is essential for item 2; without it, `TD2Pairing Ω ψ` can fail to be linear via Lean's junk-zero integral on non-integrable products, allowing `TD2Variation Ω ψ < ⊤` with no representing measure $\mu$.

## Binder and hypothesis table

Neither theorem takes a project-defined structure or bundle as a parameter. Both generalize $\Omega$ from a bounded simply connected Lipschitz domain to any open set $\Omega \subset \mathbb{R}^2$ (allowed by `plan.md` section 14; proof sketch below).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` (in `energyB_eq_energyA`) | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (lines 1162–1169). |
| `hΩ : IsOpen Ω` (in `energyB_eq_energyA`) | `ruled (plan.md section 14)` | Standing assumption that $\Omega$ is open (Section 2, line 362), dropping boundedness, simple connectivity, and Lipschitz boundary; proof sketch below confirms validity on any open $\Omega$. |
| `ψb : ℝ × ℝ → ℝ` (in `energyB_eq_energyA`) | `source` | Lifting $\psi_b$ parameterizing $\mathcal{A}$ (lines 747, 1162). |
| `ψ : ℝ × ℝ → ℝ` (in `energyB_eq_energyA`) | `source` | Function $\psi$ (lines 1162–1169). |
| `hψ : ψ ∈ classA Ω ψb` (in `energyB_eq_energyA`) | `source` | Hypothesis $\psi \in \mathcal{A}$ (line 1162). |
| `Ω : Set (ℝ × ℝ)` (in `representsTD2_iff`) | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (line 1104). |
| `hΩ : IsOpen Ω` (in `representsTD2_iff`) | `ruled (plan.md section 14)` | Standing openness of $\Omega$ (Section 2, line 362), dropping boundedness, simple connectivity, and Lipschitz boundary; proof sketch below confirms validity on any open $\Omega$. |
| `ψ : ℝ × ℝ → ℝ` (in `representsTD2_iff`) | `source` | Stream function $\psi$ (line 1107). |
| `hψ : MemW11 Ω ψ` (in `representsTD2_iff`) | `source` | Hypothesis $\psi \in W^{1,1}(\Omega)$ of `eq:XT_definition` (line 1107), ensuring $\psi \in L^1(\Omega)$ so `TD2Pairing Ω ψ` is a genuine linear distributional pairing with no junk integrals. |

### Proof sketch for the open-set generality (`plan.md` section 14)

- **`energyB_eq_energyA`:** From `hψ : ψ ∈ classA Ω ψb`, there exists an integrable density $(g_1, g_2) \in L^1(\Omega; \mathbb{R}^2)$ with `HasTD2Density Ω ψ g₁ g₂`. For every $\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2)$ with $|\Phi| \le 1$, Cauchy–Schwarz gives $\langle TD^2\psi, \Phi \rangle = \int_\Omega (g_1\Phi_1 + g_2\Phi_2) \le \int_\Omega \sqrt{g_1^2 + g_2^2}$. Conversely, on any open set $\Omega \subset \mathbb{R}^2$, smooth compactly supported approximations to $\mathbf{1}_{K_k} g / \sqrt{g_1^2 + g_2^2 + \varepsilon^2}$ along a compact exhaustion $K_k \uparrow \Omega$ satisfy $|\Phi| \le 1$ and yield pairings converging to $\int_\Omega \sqrt{g_1^2 + g_2^2}$ by dominated convergence. Multiplying by $\pi^{-1}$ gives `energyB Ω ψ = ENNReal.ofReal (energyA Ω ψ)`. Neither boundedness, connectedness, nor boundary regularity of $\Omega$ enters.
- **`representsTD2_iff`:** Since $\psi \in W^{1,1}(\Omega) \subset L^1(\Omega)$, $\Phi \mapsto \langle TD^2\psi, \Phi \rangle$ is a well-defined linear functional on $C_c^\infty(\Omega; \mathbb{R}^2)$ with operator norm equal to `TD2Variation Ω ψ` for the supremum norm $\|\Phi\|_\infty = \sup_p \sqrt{\Phi_1(p)^2 + \Phi_2(p)^2}$. On any open set $\Omega \subset \mathbb{R}^2$ (a locally compact Hausdorff second-countable space), $C_c^\infty(\Omega; \mathbb{R}^2)$ is dense in $C_0(\Omega; \mathbb{R}^2)$ in the uniform norm. Thus `TD2Variation Ω ψ < ⊤` iff the functional extends continuously to $C_0(\Omega; \mathbb{R}^2)$, iff by the Riesz–Markov–Kakutani representation theorem there exists a finite $\mathbb{R}^2$-valued Radon measure $\mu$ on $\Omega$ (extended by zero to $\Omega^c$, so `μ.variation Ωᶜ = 0` and `μ.variation Set.univ < ⊤`) representing the pairing. By density of $C_c^\infty(\Omega; \mathbb{R}^2)$ in $C_0(\Omega; \mathbb{R}^2)$, this representing measure $\mu$ is unique and satisfies `μ.variation Set.univ = TD2Variation Ω ψ`.

## Constants and witness dependencies

- `energyB_eq_energyA` introduces no existential constants or witnesses.
- In `representsTD2_iff`, the representing measure `μ` in `∃ μ, RepresentsTD2 Ω ψ μ` depends on `Ω` and `ψ` and is proved unique (`∀ μ ν, RepresentsTD2 Ω ψ μ → RepresentsTD2 Ω ψ ν → μ = ν`), matching the source.

## Comparison checks

- **Source against note:** Faithful. Both items correspond directly to the Section 5.1 prose/displays (lines 1102–1122, 1161–1170, 1222–1229), and the Fidelity section transparently explains that the paper does not state them as numbered theorems and records their open-set generality and the role of $\psi \in W^{1,1}(\Omega)$.
- **Note against Lean:** Exact match between the two items of the note's Statement and `energyB_eq_energyA` / `representsTD2_iff` (`MainTheorems.lean:579-590`).
- **Vacuity and junk values:** Non-vacuous (e.g., $\Omega = (0, 1)^2$, $\psi_b = \psi = 0$, $\mu = 0$). In `energyB_eq_energyA`, `hψ : ψ ∈ classA Ω ψb` guarantees a genuine integrable $TD^2$ density so `energyA Ω ψ ≥ 0` never takes its off-domain `0` fallback. In `representsTD2_iff`, `hψ : MemW11 Ω ψ` guarantees `IntegrableOn ψ Ω`, preventing non-integrable junk zeros in `TD2Pairing`.
- **Readability and weak targets:** Clear, exact, and directly proves both equivalences used across Section 5.
- **Challenge configuration:** Both `CrowdCollision.energyB_eq_energyA` and `CrowdCollision.representsTD2_iff` are listed in `MainTheorems.json` (now `Supplementary.json`) with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1859 notes, 0 problems` with zero mechanical warnings for `AG-Energy-Reading` (no zero-argument `Prop` definitions in its closure).
