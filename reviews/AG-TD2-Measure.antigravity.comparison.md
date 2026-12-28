# Fidelity audit: `AG-TD2-Measure`

Rechecked on 12 December 2026 against fingerprint `1e955de5314fe60512d0393039d23d376fae9c448b7f4e32aa46436680cee6b5`: the Lean definitions `CrowdCollision.measurePairing` and `CrowdCollision.RepresentsTD2` in `MainTheorems.lean:311-319` and `Spec/Definitions.lean:333-341` are unchanged since commit `3d351c35`. The prose refinement in `vault/Papers/AshrafyanGomes2026/AG-TD2-Measure.md` (commit `2cd4abfe7`, line 20) accurately states that `TD2Pairing` returns `0` when the whole integrand $\psi(2\partial_{xy}\Phi_1 + (\partial_{xx}-\partial_{yy})\Phi_2)$ is not integrable on $\Omega$ (not merely when $\psi$ is not globally integrable), and that for locally integrable $\psi$ every test-function integrand is integrable. Every row of the binder table and every definition verdict still holds.

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-TD2-Measure.md`
- **Lean declarations:** `CrowdCollision.measurePairing`, `CrowdCollision.RepresentsTD2` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:311-319`; identical copies in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:333-341`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, lines 396–404), Section 5.1 (`eq:XT_definition`, lines 1102–1122; Lemma 5.1, lines 1212–1229)
- **Fingerprint:** `1e955de5314fe60512d0393039d23d376fae9c448b7f4e32aa46436680cee6b5` (earlier audit at `3d351c35`: `2f96d511f9bd0ed98ddc64f5d975cba1ebd4677e7544f7af145376c8921602d6`)

## Premises from the source (before reading Lean)

- In Section 2 (lines 396–401), $\mathcal{M}(\Omega; \mathbb{R}^2)$ is the space of finite $\mathbb{R}^2$-valued Radon measures on $\Omega$, where $|\mu|$ denotes the total variation measure with respect to the Euclidean norm on $\mathbb{R}^2$, and $|\mu|(\Omega)$ its total mass.
- In Section 5.1 (lines 1102–1122), for $\psi \in W^{1,1}(\Omega)$ (more generally, locally integrable on an open set $\Omega$), the statement $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$ means that there is a finite $\mathbb{R}^2$-valued Radon measure $\mu$ on $\Omega$ whose pairing $\int_\Omega \Phi \cdot d\mu = \int_\Omega \Phi_1\,d\mu_1 + \int_\Omega \Phi_2\,d\mu_2$ equals the distributional pairing
  $$\langle TD^2\psi, \Phi \rangle = \int_\Omega \psi\bigl(2\partial_{xy}\Phi_1 + (\partial_{xx} - \partial_{yy})\Phi_2\bigr)\,dx\,dy$$
  for every smooth compactly supported test field $\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2)$.
- When $\mu$ is represented as a Borel vector measure on all of $\mathbb{R}^2$ (rather than on the subtype $\Omega$), matching $\mathcal{M}(\Omega; \mathbb{R}^2)$ requires both finite total variation $|\mu|(\mathbb{R}^2) < \infty$ (which on the Polish space $\mathbb{R}^2$ automatically yields a Radon measure) and zero variation outside $\Omega$, $|\mu|(\mathbb{R}^2 \setminus \Omega) = 0$ (preventing spurious mass on $\Omega^c$ that would break uniqueness and inflate total variation).

## Binder and hypothesis table

Neither declaration takes a project-defined structure or bundle as a parameter (`Plane` is the `abbrev` for `EuclideanSpace ℝ (Fin 2)` audited in `AG-Plane`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `μ : VectorMeasure (ℝ × ℝ) Plane` (in `measurePairing`) | `source` | $\mathbb{R}^2$-valued Borel vector measure on $\mathbb{R}^2$ (Section 2, line 396; Section 5.1, line 1108), valued in Euclidean `Plane` so its variation uses the Euclidean norm. |
| `Φ₁ : ℝ × ℝ → ℝ` (in `measurePairing`) | `source` | First scalar component $\Phi_1$ of a test field $\Phi = (\Phi_1, \Phi_2)$ (lines 1113, 1212–1215). |
| `Φ₂ : ℝ × ℝ → ℝ` (in `measurePairing`) | `source` | Second scalar component $\Phi_2$ of a test field $\Phi = (\Phi_1, \Phi_2)$ (lines 1113, 1212–1215). |
| `Ω : Set (ℝ × ℝ)` (in `RepresentsTD2`) | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (line 1104). |
| `ψ : ℝ × ℝ → ℝ` (in `RepresentsTD2`) | `source` | Stream function $\psi$ whose distributional $TD^2\psi$ is represented (line 1107). |
| `μ : VectorMeasure (ℝ × ℝ) Plane` (in `RepresentsTD2`) | `source` | Candidate finite $\mathbb{R}^2$-valued measure representing $TD^2\psi$ on $\Omega$ (lines 1108, 1148). |

## Definition evaluation

1. **Body:**
   - `measurePairing μ Φ₁ Φ₂ := (∫ᵛ p, Φ₁ p ∂•μ) 0 + (∫ᵛ p, Φ₂ p ∂•μ) 1`: uses Mathlib's `VectorMeasure.integral μ Φᵢ (lsmul ℝ ℝ)` valued in `Plane = EuclideanSpace ℝ (Fin 2)` and extracts coordinates `0` and `1`. For any $\Phi_1, \Phi_2$ integrable with respect to `μ.variation` (in particular, any bounded Borel or $C_c(\Omega)$ functions when `μ.variation Set.univ < ⊤`), coordinate projection commutes with the vector integral, so this equals $\int \Phi_1\,d\mu_1 + \int \Phi_2\,d\mu_2 = \int \Phi \cdot d\mu$.
   - `RepresentsTD2 Ω ψ μ := μ.variation Set.univ < ⊤ ∧ μ.variation Ωᶜ = 0 ∧ ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ → TD2Pairing Ω ψ Φ₁ Φ₂ = measurePairing μ Φ₁ Φ₂`:
     - `μ.variation` is Mathlib's total variation measure computed with the norm of `Plane` (`EuclideanSpace ℝ (Fin 2)`), i.e., the Euclidean norm.
     - `μ.variation Set.univ < ⊤` ensures finite total mass and, since `ℝ × ℝ` is Polish with Borel $\sigma$-algebra, automatic Radon regularity; it also guarantees that every test function $\Phi_i \in C_c^\infty(\Omega)$ is integrable with respect to `μ.variation`, so `measurePairing μ Φ₁ Φ₂` never takes a junk value inside `RepresentsTD2`.
     - `μ.variation Ωᶜ = 0` ensures $\mu$ has no mass outside $\Omega$, giving canonical bijection with $\mathcal{M}(\Omega; \mathbb{R}^2)$ for open $\Omega$.
     - Testing against all `IsTestFn Ω Φ₁` and `IsTestFn Ω Φ₂` matches $\Phi = (\Phi_1, \Phi_2) \in C_c^\infty(\Omega; \mathbb{R}^2)$ (note: `IsTestFn Ω Φ` requires `tsupport Φ ⊆ Ω`, avoiding the `HasCompactSupport` trap).
2. **Carrier or type:**
   - `measurePairing : VectorMeasure (ℝ × ℝ) Plane → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ`.
   - `RepresentsTD2 : Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → VectorMeasure (ℝ × ℝ) Plane → Prop`.
   - Both match the package's types cleanly.
3. **Representative independence and well-definedness:**
   - `measurePairing μ Φ₁ Φ₂` depends only on the `μ.variation`-a.e. equivalence classes of `Φ₁` and `Φ₂`.
   - `RepresentsTD2 Ω ψ μ` depends only on the Lebesgue-a.e. equivalence class of `ψ` on `Ω` (since `TD2Pairing` integrates over `Ω` with respect to Lebesgue measure). For locally integrable `ψ` on an open set `Ω`, the representing measure `μ` is unique (by density of $C_c^\infty(\Omega)$ in $C_0(\Omega)$ and `μ.variation Ωᶜ = 0`).
4. **Characterization of what the source means (not merely consistency):**
   - For locally integrable $\psi$ on open $\Omega$ (in particular $\psi \in W^{1,1}(\Omega)$), `RepresentsTD2 Ω ψ μ` characterizes exactly that $\mu \in \mathcal{M}(\Omega; \mathbb{R}^2)$ (extended by zero off $\Omega$) is the distributional measure $TD^2\psi$, with Euclidean total variation `μ.variation Set.univ = |TD^2ψ|(Ω)`.
   - Consistent with the project's already-approved definitions `AG-TD2-Pairing`, `AG-TD2-Density`, and `AG-TD2-Variation`, local integrability of $\psi$ is not bundled into `RepresentsTD2`; the note's Statement explicitly specifies that it represents $TD^2\psi$ only for locally integrable $\psi$ and explicitly records the junk-zero behavior of `TD2Pairing` for non-integrable $\psi$ (and of `measurePairing` for fields not integrable w.r.t. `μ.variation`).
5. **Independence of arbitrary choices:**
   - Neither declaration uses `Classical.choose` or division. Both integrals (`TD2Pairing` and `∫ᵛ`) default to `0` on non-integrable inputs; the note explicitly documents both off-domain conventions in its Statement (line 20). On locally integrable $\psi$ and finite-variation $\mu$, all test pairings are genuine integrals with no fallback.

## Comparison checks

- **Source against note:** Faithful. The note accurately describes the Euclidean-norm vector measure on $\mathbb{R}^2$ with zero variation off $\Omega$, matches Section 2 and Section 5.1, and explicitly documents the off-domain junk-integral conventions for both `measurePairing` and `RepresentsTD2`. (Minor non-substantive note: the Fidelity section cites `eq:XT_definition` as lines 1095–1115 rather than 1102–1122 in the current TeX source; line 1103 is exact for `eq:XT_definition`.)
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:311-319`, and `Spec/Definitions.lean:333-341`. Docstrings match the bodies.
- **Vacuity and junk values:** Non-vacuous (`ψ = 0, μ = 0` witnesses `RepresentsTD2 Ω 0 0` on any $\Omega$; smooth $\psi$ on bounded $\Omega$ has representing measure `(TD2 ψ) · volume.restrict Ω`). Off-domain junk values are explicitly documented in the Statement.
- **Readability:** Clear, idiomatic use of Mathlib's `VectorMeasure`, `VectorMeasure.variation`, and `∫ᵛ`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1328 notes, 0 problems` with zero mechanical warnings for `AG-TD2-Measure` (no zero-argument `Prop` definitions in its closure).
