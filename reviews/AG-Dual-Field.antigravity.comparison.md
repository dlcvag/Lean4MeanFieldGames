# Fidelity audit: `AG-Dual-Field`

Rechecked on 11 December 2026: the Lean definition `CrowdCollision.IsDualField` is unchanged since commit `9a3d24d6`, and the prose `## Statement` in `vault/Papers/AshrafyanGomes2026/AG-Dual-Field.md` was refined in `b9e8a6d39` to qualify density uniqueness to open sets `Ω` and note the empty-interior distinction. Every row of the binder table and every definition verdict still holds.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Dual-Field.md`
- **Lean declaration:** `CrowdCollision.IsDualField` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:349-353`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:371-375`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 5.5 (`sec:dense_duality`, lines 1809–1816)
- **Fingerprint:** `b4ccc96281781dc937f489ab3199b09809fdeb3df74633b26da9e51ae1880da2`

## Premises from the source (before reading Lean)

In Section 5.5 (lines 1809–1816), the set $\mathcal{Z}$ of admissible dual fields on $\Omega \subset \mathbb{R}^2$ is defined as the set of fields $Z = (Z_1, Z_2) \in L^\infty(\Omega; \mathbb{R}^2)$ satisfying
$$|Z| \le 1 \quad \text{a.e. in } \Omega, \qquad \int_\Omega Z \cdot TD^2 h\,dx\,dy = 0 \quad \text{for every } h \in \mathcal{V}_0,$$
where $|Z| = \sqrt{Z_1^2 + Z_2^2}$ is the Euclidean norm and $\mathcal{V}_0 = \{h \in W^{1,1}_0(\Omega) : TD^2 h \in L^1(\Omega; \mathbb{R}^2)\}$ is the space of admissible variations.

Key soundness requirements for Lean:
- Measurability of $Z_1, Z_2$ on $\Omega$ (`AEStronglyMeasurable ... (volume.restrict Ω)`) must be explicitly included so that a non-measurable bounded field cannot satisfy the orthogonality integral via Lean's junk `0` fallback.
- The norm bound must be Euclidean ($Z_1^2 + Z_2^2 \le 1$) and held almost everywhere on $\Omega$ (`∀ᵐ p ∂(volume.restrict Ω)`) to match $L^\infty(\Omega; \mathbb{R}^2)$ representative classes.

## Binder and hypothesis table

`CrowdCollision.IsDualField` takes three arguments and uses no project-defined structures or bundles as parameters (it relies on `admissibleVariations` and `HasTD2Density`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (lines 1810–1815). |
| `Z₁ : ℝ × ℝ → ℝ` | `source` | First scalar component of $Z = (Z_1, Z_2) \in L^\infty(\Omega; \mathbb{R}^2)$ (lines 1810–1814). |
| `Z₂ : ℝ × ℝ → ℝ` | `source` | Second scalar component of $Z = (Z_1, Z_2) \in L^\infty(\Omega; \mathbb{R}^2)$ (lines 1810–1814). |

## Definition evaluation

1. **Body:**
   - `AEStronglyMeasurable Z₁ (volume.restrict Ω) ∧ AEStronglyMeasurable Z₂ (volume.restrict Ω) ∧ (∀ᵐ p ∂(volume.restrict Ω), Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1) ∧ ∀ h ∈ admissibleVariations Ω, ∀ g₁ g₂, HasTD2Density Ω h g₁ g₂ → ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p) = 0`.
   - The first three conjuncts are strictly equivalent to $Z = (Z_1, Z_2) \in L^\infty(\Omega; \mathbb{R}^2)$ with Euclidean norm $|Z| \le 1$ a.e. on $\Omega$.
   - Since $Z_1, Z_2$ are a.e. strongly measurable and essentially bounded by $1$ on $\Omega$, and `HasTD2Density Ω h g₁ g₂` ensures `IntegrableOn g₁ Ω` and `IntegrableOn g₂ Ω`, the product $Z_1 g_1 + Z_2 g_2$ is guaranteed integrable on $\Omega$, completely ruling out junk zero integrals.
   - Quantifying over all $h \in \mathcal{V}_0$ and all densities $(g_1, g_2)$ of $TD^2 h$ matches $\int_\Omega Z \cdot TD^2 h\,dx\,dy = 0$ cleanly without `Classical.choose`.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop`, matching the package's two-component field convention.
3. **Representative independence and well-definedness:**
   - Every conjunct (`AEStronglyMeasurable` on `volume.restrict Ω`, `∀ᵐ p ∂(volume.restrict Ω)`, and `∫ p in Ω`) depends exclusively on the Lebesgue-a.e. equivalence classes of $Z_1, Z_2$ on $\Omega$; modifying $Z_1, Z_2$ on a null set or outside $\Omega$ preserves `IsDualField Ω Z₁ Z₂`.
   - On open sets $\Omega$, densities $(g_1, g_2)$ of $TD^2 h$ are unique a.e., so quantifying over all densities is equivalent to testing against any one density.
4. **Characterization of what the source means (not merely consistency):**
   - Exact characterization of $Z \in \mathcal{Z}$ from Section 5.5 (lines 1809–1816), under the package's `MemW110` convention for $\mathcal{V}_0$.
5. **Independence of arbitrary choices:**
   - Pure `Prop` with no `Classical.choose`, no division, and no junk integrals.

## Comparison checks

- **Source against note:** Faithful. The note accurately states measurability, the Euclidean a.e. bound $Z_1^2 + Z_2^2 \le 1$, and orthogonality against every admissible variation and density, and notes integrability of $Z \cdot g$ and representative independence. (Minor non-substantive note: the Fidelity section cites lines 1803–1812, corresponding to lines 1809–1816 in the current TeX source.)
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:349-353`, and `Spec/Definitions.lean:371-375`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (`IsDualField Ω 0 0` holds for every $\Omega$, and `IsDualField unitSquare 1 0` holds on $(0, 1)^2$; `IsDualField unitSquare 2 0` fails). Measurability plus essential boundedness eliminates junk integrals.
- **Readability:** Clear, direct, and faithful to the paper's dual class $\mathcal{Z}$.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1168 notes, 0 problems` with zero mechanical warnings for `AG-Dual-Field` (no zero-argument `Prop` definitions in its closure).
