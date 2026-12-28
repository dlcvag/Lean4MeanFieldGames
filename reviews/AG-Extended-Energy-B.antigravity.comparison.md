# Fidelity audit: `AG-Extended-Energy-B`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Extended-Energy-B.md`
- **Lean declaration:** `CrowdCollision.extEnergyB` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:340-341`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:362-363`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 5.4 (display at lines 1678–1686)
- **Fingerprint:** `3b62f8748d9fbbe75d1584c4e6035d61d180e84724e82cd3a38a6411dc4804c2`

## Premises from the source (before reading Lean)

In Section 5.4 (lines 1678–1686), for a planar domain $\Omega \subset \mathbb{R}^2$, fixed lifting $\psi_b$ defining the relaxed admissible class $\mathcal{B} = \{\psi \in W^{1,1}(\Omega) : TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2), \; \psi - \psi_b \in W^{1,1}_0(\Omega)\}$, and $\psi \in W^{1,1}(\Omega)$, the extended relaxed energy is defined by
$$\overline{\mathcal{J}}[\psi] := \begin{cases} \mathcal{J}[\psi], & \psi \in \mathcal{B}, \\[1mm] +\infty, & \psi \notin \mathcal{B}, \end{cases}$$
where $\mathcal{J}[\psi] = \pi^{-1}|TD^2\psi|(\Omega) \in [0, \infty)$. Extending this formula to arbitrary functions $\psi : \mathbb{R}^2 \to \mathbb{R}$ leaves the $\psi \in \mathcal{B}$ branch identical (since $\mathcal{B} \subseteq W^{1,1}(\Omega)$) and assigns $+\infty$ outside $\mathcal{B}$.

## Binder and hypothesis table

`CrowdCollision.extEnergyB` takes three arguments and uses no project-defined structures or bundles as parameters (it relies on `classB` and `energyB`, defined in `MainTheorems.lean:192-197`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (lines 1664, 1680–1685). |
| `ψb : ℝ × ℝ → ℝ` | `source` | Fixed lifting $\psi_b$ parameterizing the relaxed class $\mathcal{B}$ (equation `eq:relaxed_class_B`, line 1127; implicit parameter of $\mathcal{B}$ in lines 1683–1684). |
| `ψ : ℝ × ℝ → ℝ` | `source` | Stream function $\psi$ at which $\overline{\mathcal{J}}$ is evaluated (lines 1664, 1680). |

## Definition evaluation

1. **Body:**
   - `if ψ ∈ classB Ω ψb then energyB Ω ψ else ⊤`.
   - Matches lines 1680–1685 verbatim: when `ψ ∈ classB Ω ψb`, it returns `energyB Ω ψ = ENNReal.ofReal π⁻¹ * TD2Variation Ω ψ`; otherwise it returns `⊤` ($+\infty$).
   - Because `ψ ∈ classB Ω ψb` enforces `MemW11 Ω ψ` and `TD2Variation Ω ψ < ⊤`, the `then` branch is only ever evaluated on $\psi \in W^{1,1}(\Omega)$ with finite variation, so `TD2Pairing` and `energyB` take no junk values there.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ENNReal`, faithfully representing $[0, \infty]$-valued extended functionals.
3. **Representative independence and well-definedness:**
   - Both `classB Ω ψb` and `energyB Ω ψ` depend only on the a.e. equivalence classes of $\psi_b$ and $\psi$ on $\Omega$. Modifying either function on a null set or outside $\Omega$ leaves `extEnergyB Ω ψb ψ` unchanged.
4. **Characterization of what the source means (not merely consistency):**
   - Exact characterization of $\overline{\mathcal{J}}[\psi]$ from lines 1680–1685 on all of $W^{1,1}(\Omega)$ (and naturally $+\infty$ off $W^{1,1}(\Omega)$, matching `relaxEnergy`).
5. **Independence of arbitrary choices:**
   - `open Classical` only supplies classical decidability for the `Prop` membership `ψ ∈ classB Ω ψb`; there is no `Classical.choose`, no division, and no off-domain junk fallback.

## Comparison checks

- **Source against note:** Faithful. The note reproduces the piecewise definition, states its $[0, \infty]$ codomain, and transparently notes in Fidelity that extending the domain from $W^{1,1}(\Omega)$ to all functions $\mathbb{R}^2 \to \mathbb{R}$ is harmless because $\mathcal{B} \subseteq W^{1,1}(\Omega)$.
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:340-341`, and `Spec/Definitions.lean:362-363`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (`extEnergyB Ω 0 0 = 0`; `extEnergyB Ω 0 ψ = ⊤` whenever $\psi \notin \mathcal{B}$). No junk values occur.
- **Readability:** Minimal, clear, exact piecewise definition.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Extended-Energy-B` (no zero-argument `Prop` definitions in its closure).
