# Fidelity audit: `AG-Admissible-Variations`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Admissible-Variations.md`
- **Lean declaration:** `CrowdCollision.admissibleVariations` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:344-345`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:366-367`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 5.5 (`sec:dense_duality`, lines 1801–1808)
- **Fingerprint:** `d9f4e0172c13af4e8f57f6f7aaea79b73a9e969390b33d181d3481a132de9665`

## Premises from the source (before reading Lean)

In Section 5.5 (lines 1801–1808), for a planar domain $\Omega \subset \mathbb{R}^2$, the space of admissible variations preserving the prescribed boundary trace is defined as
$$\mathcal{V}_0 := \{h \in W^{1,1}_0(\Omega) : TD^2 h \in L^1(\Omega; \mathbb{R}^2)\},$$
so that $\mathcal{A} = \psi_b + \mathcal{V}_0$. By the owner's ruling of 29 November 2026 (`examples/AshrafyanGomes2026/CONVENTIONS.md`, "`W^{1,1}_0(Ω)`"; `paper_registry/AshrafyanGomes2026.toml`, finding `AG-W110-CLOSURE`), $W^{1,1}_0(\Omega)$ is formalized as the $W^{1,1}(\Omega)$-closure of $C_c^\infty(\Omega)$ (`MemW110 Ω`), which agrees with the zero-trace subspace on Lipschitz domains.

## Binder and hypothesis table

`CrowdCollision.admissibleVariations` takes one argument `(Ω : Set (ℝ × ℝ))` and uses no project-defined structures or bundles as parameters (it relies on `MemW110` and `HasTD2Density`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Section 5.5, lines 1805–1806). |

## Definition evaluation

1. **Body:**
   - `{h | MemW110 Ω h ∧ ∃ g₁ g₂, HasTD2Density Ω h g₁ g₂}`.
   - Matches $\mathcal{V}_0 := \{h \in W^{1,1}_0(\Omega) : TD^2 h \in L^1(\Omega; \mathbb{R}^2)\}$ directly: `MemW110 Ω h` expresses $h \in W^{1,1}_0(\Omega)$ (and includes `IntegrableOn h Ω`, ensuring `TD2Pairing Ω h Φ₁ Φ₂` inside `HasTD2Density` is never a junk integral), and `∃ g₁ g₂, HasTD2Density Ω h g₁ g₂` expresses $TD^2 h \in L^1(\Omega; \mathbb{R}^2)$.
   - Since `MemW110 Ω h` implies `MemW11 Ω h`, the relation $\psi \in \mathcal{A} \iff \psi - \psi_b \in \mathcal{V}_0$ holds for every lifting $\psi_b \in \mathcal{A}$.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → Set (ℝ × ℝ → ℝ)`, matching the package's function-set type used by `classA`, `classB`, and `zeroTraceKernel`.
3. **Representative independence and well-definedness:**
   - Both `MemW110 Ω h` and `HasTD2Density Ω h g₁ g₂` depend only on the a.e. equivalence class of $h$ on $\Omega$, so modifying $h$ on a null set or outside $\Omega$ preserves membership in `admissibleVariations Ω`.
4. **Characterization of what the source means (not merely consistency):**
   - Exact characterization of $\mathcal{V}_0$ from lines 1803–1807 under the owner's 29 November 2026 ruling on $W^{1,1}_0(\Omega)$ (`MemW110`).
5. **Independence of arbitrary choices:**
   - Pure set comprehension using existential quantification over $(g_1, g_2)$ (unique a.e. on open $\Omega$); no `Classical.choose`, division, or junk/fallback values.

## Comparison checks

- **Source against note:** Faithful. The note reproduces lines 1803–1807, explicitly explains why `MemW110` prevents the non-integrable junk case of `HasTD2Density`, and transparently notes the `MemW110` closure convention in Fidelity.
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:344-345`, and `Spec/Definitions.lean:366-367`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (`0 ∈ admissibleVariations Ω`, and every `φ` with `IsTestFn Ω φ` belongs to `admissibleVariations Ω` with density `TD2 φ`). No junk integrals occur because `MemW110 Ω h` entails `IntegrableOn h Ω`.
- **Readability:** Minimal, clean, and standard.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Admissible-Variations` (no zero-argument `Prop` definitions in its closure).
