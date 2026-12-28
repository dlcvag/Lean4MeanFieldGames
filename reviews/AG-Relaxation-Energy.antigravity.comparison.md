# Fidelity audit: `AG-Relaxation-Energy`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxation-Energy.md`
- **Lean declaration:** `CrowdCollision.relaxEnergy` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:334-336`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:356-358`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 5.4 (`eq:J_rel_definition`, lines 1664–1678)
- **Fingerprint:** `f6355f9026f0d47c583a198fd5696727b025fe8a9304ad0d04589a5beb90d236`

## Premises from the source (before reading Lean)

In Section 5.4 (equation `eq:J_rel_definition`, lines 1664–1677), for a planar domain $\Omega \subset \mathbb{R}^2$, fixed lifting $\psi_b$ determining the unrelaxed admissible class $\mathcal{A}$, and $\psi \in W^{1,1}(\Omega)$, the relaxation of $J$ on $\mathcal{A}$ in the strong $W^{1,1}(\Omega)$ topology is defined by
$$J_{\mathrm{rel}}[\psi] := \inf \left\{ \liminf_{k \to \infty} J[\psi_k] : \psi_k \in \mathcal{A}, \quad \psi_k \to \psi \text{ in } W^{1,1}(\Omega) \right\} \in [0, \infty],$$
with the explicit convention $\inf \varnothing = +\infty$.

Key formalization requirements:
- Values must live in $[0, \infty]$ (`ENNReal`, a complete linear order) so that $\inf \varnothing = +\infty$ (not `0`, as `Real.sInf ∅` would give).
- The $\liminf$ must be taken in `ENNReal` (after converting the nonnegative real energies $J[\psi_k]$ via `ENNReal.ofReal`), avoiding the `Real` conditionally-complete-lattice junk value `0` when $J[\psi_k] \to +\infty$.
- Each $\psi_k$ must lie in $\mathcal{A}$ (so `energyA` never hits its off-domain `0` fallback) and converge strongly to $\psi$ in $W^{1,1}(\Omega)$.

## Binder and hypothesis table

`CrowdCollision.relaxEnergy` takes three arguments and uses no project-defined structures or bundles as parameters (it relies on `classA`, `energyA`, and `TendstoW11`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (lines 1664–1675). |
| `ψb : ℝ × ℝ → ℝ` | `source` | Fixed lifting $\psi_b$ defining $\mathcal{A}$ (Assumption A3, line 730; `eq:unrelaxed_class_A`, line 747; implicit parameter of $\mathcal{A}$ in `eq:J_rel_definition`, line 1671). |
| `ψ : ℝ × ℝ → ℝ` | `source` | Stream function $\psi$ at which $J_{\mathrm{rel}}$ is evaluated (lines 1664–1666). |

## Definition evaluation

1. **Body:**
   - `⨅ (ψs : ℕ → ℝ × ℝ → ℝ) (_ : ∀ k, ψs k ∈ classA Ω ψb) (_ : TendstoW11 Ω ψs ψ), Filter.liminf (fun k => ENNReal.ofReal (energyA Ω (ψs k))) Filter.atTop`.
   - `⨅` in `ENNReal` yields `⊤` ($+\infty$) when no admissible approximating sequence exists, matching $\inf \varnothing = +\infty$.
   - `Filter.liminf` is evaluated in the complete lattice `ENNReal` on `ENNReal.ofReal (energyA Ω (ψs k))`, so sequences with $J[\psi_k] \to +\infty$ have $\liminf = \top$ rather than a real-valued fallback `0`.
   - Every $\psi_k$ satisfies `ψs k ∈ classA Ω ψb`, ensuring `HasTD2Density Ω (ψs k) g₁ g₂` for integrable $(g_1, g_2)$, so `energyA Ω (ψs k) = π⁻¹ * ∫_Ω √(g₁^2 + g₂^2) ≥ 0` never enters its `else 0` branch or a junk integral, and `ENNReal.ofReal` is exact.
   - `TendstoW11 Ω ψs ψ` (audited and passed in `AG-W11-Convergence`) enforces strong $W^{1,1}(\Omega)$ convergence (and forces the infimum to be `⊤` whenever $\psi \notin W^{1,1}(\Omega)$).
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ENNReal`, faithfully encoding $[0, \infty]$-valued extended functionals.
3. **Representative independence and well-definedness:**
   - `classA Ω ψb`, `TendstoW11 Ω ψs ψ`, and `energyA Ω (ψs k)` depend only on the a.e. equivalence classes of $\psi_b$, $\psi$, and $\psi_k$ on $\Omega$. Modifying $\psi_b$ or $\psi$ on a null set or outside $\Omega$ leaves `relaxEnergy Ω ψb ψ` unchanged.
4. **Characterization of what the source means (not merely consistency):**
   - Exact one-to-one formalization of equation `eq:J_rel_definition` (lines 1665–1677) for all $\psi \in W^{1,1}(\Omega)$ (and naturally extending to $+\infty$ off $W^{1,1}(\Omega)$, matching $\overline{\mathcal{J}}$).
5. **Independence of arbitrary choices:**
   - `relaxEnergy` itself introduces no `Classical.choose` or division. Inside `energyA Ω (ψs k)`, the chosen $L^1$ density of $TD^2\psi_k$ is unique a.e. on any open set $\Omega$ (fundamental lemma of calculus of variations), so the value is independent of `Classical.choose` on open $\Omega$.

## Comparison checks

- **Source against note:** Faithful. The note reproduces equation `eq:J_rel_definition`, explicitly records the $[0, \infty]$ codomain, the $\liminf$ in $[0, \infty]$, the $\inf \varnothing = +\infty$ convention, and the behavior for $\psi \notin W^{1,1}(\Omega)$.
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:334-336`, and `Spec/Definitions.lean:356-358`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (`relaxEnergy Ω 0 0 = 0` via constant sequence $\psi_k \equiv 0 \in \mathcal{A}$; `relaxEnergy Ω 0 ψ = ⊤` for $\psi \notin W^{1,1}(\Omega)$). No junk `sInf ∅ = 0`, no junk real `liminf`, and `energyA` is only evaluated on $\psi_k \in \mathcal{A}$.
- **Readability:** Concise, exact, and idiomatic `ENNReal` lattice formulation.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Relaxation-Energy` (no zero-argument `Prop` definitions in its closure).
