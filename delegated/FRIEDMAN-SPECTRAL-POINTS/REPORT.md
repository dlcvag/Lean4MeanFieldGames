# Report: FRIEDMAN-SPECTRAL-POINTS

## Summary

Formalized Section 6.8 of Avner Friedman, *Foundations of Modern Analysis* (Dover 1982, printed pp. 234–236) in `lean/AnalysisBase/FunctionalAnalysis/SpectralFamilySpectrum.lean` (module `AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrum`, namespace `AnalysisBase.FunctionalAnalysis`), over any scalar field `𝕜` with `[RCLike 𝕜]` and any Hilbert space `H` with `[CompleteSpace H]`. Wrote the companion proposal `docs/proposals/FRIEDMAN-SPECTRAL-POINTS.md`.

### Implemented Results

1. **Strong right limit `E(μ + 0)`** (`SpectralFamily.rightLimit`, §6.7–6.8 preliminary):
   - `SpectralFamily.rightLimit`: bounded linear operator sending `x` to `lim_{λ ↘ μ} E λ x`.
   - `SpectralFamily.tendsto_rightLimit`, `SpectralFamily.isStarProjection_rightLimit`, `SpectralFamily.le_rightLimit`, `SpectralFamily.rightLimit_le_of_lt`, `SpectralFamily.isStarProjection_rightLimit_sub`, `SpectralFamily.rightLimit_eq_self_iff_forall_continuousAt`.
2. **Friedman, Theorem 6.8.1 (p. 234)**:
   - `mem_resolventSet_and_resolvent_eq_spectralIntegral`: if `E` is constant on `(α, β)` with `α < lam₀ < β`, and `ψ : ℝ → 𝕜` is continuous on `[m, M]` with `ψ t = (lam₀ - t)⁻¹` on `[m, M] \ (α, β)`, then `(lam₀ : 𝕜) ∈ resolventSet 𝕜 A` and `resolvent A (lam₀ : 𝕜) = spectralIntegral E hmM ψ hψ`.
   - `mem_resolventSet_of_spectralFamily_const_on_Ioo`: resolvent membership corollary constructing such a `ψ`.
3. **Friedman, Theorem 6.8.2 (p. 235)**:
   - `exists_const_Ioo_of_mem_resolventSet`: if `(lam₀ : 𝕜) ∈ resolventSet 𝕜 A`, then there exist `α < lam₀ < β` such that `E` is constant on `(α, β)`.
4. **Friedman, §6.8 remark (p. 235)**:
   - `mem_spectrum_iff_not_exists_const_Ioo`: `(lam₀ : 𝕜) ∈ spectrum 𝕜 A` iff `E` is not constant on any open interval `(α, β)` containing `lam₀`.
5. **Friedman, Corollary 6.8.4 (p. 236)**:
   - `apply_eq_smul_iff_rightLimit_sub_apply_eq`: `A x = (lam₀ : 𝕜) • x ↔ (E.rightLimit lam₀ - E lam₀) x = x`.
   - `ker_sub_smul_eq_range_rightLimit_sub`: `LinearMap.ker (A - (lam₀ : 𝕜) • 1) = LinearMap.range (E.rightLimit lam₀ - E lam₀)`.
6. **Friedman, Theorem 6.8.3 (pp. 235–236)**:
   - `exists_eigenvector_iff_rightLimit_ne`: `(∃ x : H, x ≠ 0 ∧ A x = (lam₀ : 𝕜) • x) ↔ E.rightLimit lam₀ ≠ E lam₀`.

No theorems were left unproved (`0` `sorry`s).

## Prior Coverage in Mathlib and `lean/`

- **Mathlib** (`Mathlib.Algebra.Algebra.Spectrum.Basic`): already provides `resolventSet`, `resolvent`, `spectrum`, `spectrum.mem_resolventSet_iff`, and `Ring.inverse_mul_cancel`; it does not contain spectral-family resolvent/eigenvalue characterizations (Theorems 6.8.1–6.8.3 or Corollary 6.8.4).
- **`lean/`**: `AnalysisBase.FunctionalAnalysis.SpectralFamily` provides `SpectralFamily` (left-continuous projections `E : ℝ → H →L[𝕜] H`), order/projection lemmas, `apply_left_eq_zero`, `apply_right_eq_self`, and `tendsto_left`. `AnalysisBase.FunctionalAnalysis.SpectralIntegral` provides `TaggedPartition`, `riemannStieltjesSum`, `spectralIntegral`, `eq_spectralIntegral_of_tendsto`, and multiplicativity/linearity. `AnalysisBase.FunctionalAnalysis.SelfAdjointSpectrum` characterizes the general self-adjoint spectrum/approximate eigenvalues, not the `SpectralFamily` characterizations.

## New Definitions Requiring Approval

- `AnalysisBase.FunctionalAnalysis.SpectralFamily.rightLimit` (documented in `docs/proposals/FRIEDMAN-SPECTRAL-POINTS.md` under proposed note `Spectral-Family-Right-Limit`).

## Source Misprints and Conventions Flagged for Landing

`paper_registry/misprints/Friedman1982.md` and `paper_registry/Friedman1982.toml` are outside `allowed_paths` for this packet and were left untouched. The following source items should be recorded there on or after landing:

1. **Friedman eq. (6.8.1) and (6.8.3), printed p. 234 (sign misprint)**: Friedman defines `R(λ; A) = (λ I - A)⁻¹` at the top of p. 234, yet prints `ψ(λ) = 1 / (λ - λ₀)` in (6.8.1) and (6.8.3), which evaluates to `(A - λ₀ I)⁻¹ = -R(λ₀; A)` (counterexample: `A = 0, λ₀ = 1`). The Lean theorem uses the true identity `ψ t = ((lam₀ : 𝕜) - (t : 𝕜))⁻¹`.
2. **Friedman eq. (6.8.4), printed p. 236 (subscript typo)**: Prints `(E_{λ₀ - 0} - E_{λ₀}) x₀ = x₀` two lines before concluding `E_{λ₀ + 0} ≠ E_{λ₀}`; for a left-continuous spectral family (`E_{λ₀ - 0} = E_{λ₀}`), this should read `(E_{λ₀ + 0} - E_{λ₀}) x₀ = x₀`.
3. **Jump direction vs. `TASK.md`**: `TASK.md` wrote `E(λ₀) - E(λ₀ - 0)` from memory. Because `SpectralFamily` is left-continuous (`E.tendsto_left`), Friedman Theorems 6.8.3–6.8.4 use `E.rightLimit lam₀ - E lam₀` (`E(λ₀ + 0) - E(λ₀)`).

## Vault Collisions and Proposal Sync

- Checked all 6 proposed note names (`Spectral-Family-Right-Limit`, `Spectral-Family-Constant-Resolvent`, `Spectral-Family-Resolvent-Constant`, `Spectral-Family-Spectrum-Characterization`, `Spectral-Family-Eigenspace-Jump-Range`, `Spectral-Family-Eigenvalue-Jump`) against `vault/`: `0` collisions.
- Verified all 14 public declarations in `SpectralFamilySpectrum.lean` match their signatures in `docs/proposals/FRIEDMAN-SPECTRAL-POINTS.md`.

## Verification

Run in `~/WorkLocal/lean4mfg/delegated/FRIEDMAN-SPECTRAL-POINTS` on branch `work/FRIEDMAN-SPECTRAL-POINTS`:

- `python3 tools/mfg.py preflight`: exited `0` (`Pre-flight: no problems found`; 1 non-failing warning: `SpectralFamilySpectrum.lean` has 1204 lines, over about 1000).
- `python3 tools/mfg.py with-slot --light --purpose "Build and axiom-check SpectralFamilySpectrum" -- sh -c 'lake build AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrum check_axioms && lake exe check_axioms AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrum'`:
  - exited `0`; `Build completed successfully (9056 jobs).`
  - `check_axioms: OK (265 declarations)`
  - zero new warnings or linter issues in `SpectralFamilySpectrum.lean` (only the standard project-wide `imports Mathlib ... module system` notice).
- `mfg` static checks (`source_problems`, `import_problems`, `structure_problems`): all `[]`.
- Full `python3 tools/mfg.py check` (including downstream packages and `refresh`) is deferred to landing (`mfg.py check` modifies generated files outside `packet.toml`'s `allowed_paths`).
