# Fidelity Comparison: `FGU-Regularity-H`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption (H1) (`a:regularityH`), lines 380–381, and Notation, line 367):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ and momentum derivative $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$.
- **Conditions:**
  1. $H$ is defined on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$ (1-periodic in $x$).
  2. $H$ is measurable on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$.
  3. For a.e. $x \in \mathbb{T}^d$, the map $(p, m) \mapsto H(x, p, m)$ is continuous on $\mathbb{R}^d \times \mathbb{R}^+$.
  4. For a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$, $q \mapsto H(x, q, m)$ is differentiable at $p$ with $p$-gradient $D_p H(x, p, m)$ (line 367).
  5. For a.e. $x \in \mathbb{T}^d$, the $p$-gradient map $(p, m) \mapsto D_p H(x, p, m)$ is continuous on $\mathbb{R}^d \times \mathbb{R}^+$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$ on the coordinate model. |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Momentum gradient $D_p H(x, p, m)$. |
| `periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | `source` | Periodicity in $x$ encoding that $H$ is defined on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$. |
| `measurable_H : Measurable (fun xpm : (Fin d → ℝ) × (Fin d → ℝ) × {m : ℝ // 0 < m} => H xpm.1 xpm.2.1 xpm.2.2)` | `ruled` | Joint Borel measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$, per author decision recorded in `docs/SPEC_CHANGES.md` ("2 November 2026: `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`"). |
| `continuous_H_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => H x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hasFDerivAt_H_p : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (DpH x p m))) p` | `source` | Differentiability of $q \mapsto H(x, q, m)$ at $p$ with derivative $w \mapsto D_p H(x, p, m) \cdot w$ for $m > 0$ and a.e. $x$ (lines 367 and 381). |
| `continuous_DpH_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => DpH x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** The five fields of `RegularityH` (`periodic_H`, `measurable_H`, `continuous_H_pm`, `hasFDerivAt_H_p`, `continuous_DpH_pm`) accurately encode (H1) (`a:regularityH`, lines 380–381) and the meaning of the $p$-gradient $D_p H$ (line 367).
2. **Verdict on Carrier/Type (`PASS`):** `RegularityH` is a `Prop`-valued relational structure on `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` and `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`.
3. **Verdict on Representative Independence (`PASS`):** The pointwise regularity clauses (`continuous_H_pm`, `hasFDerivAt_H_p`, `continuous_DpH_pm`) hold for `∀ᵐ x ∂(volume.restrict (UnitCube d))` and restrict to `0 < m`, so values of $H$ and $D_p H$ at $m \le 0$ are never constrained or used.
4. **Verdict on Characterizing the Source Concept (`PASS`):** By uniqueness of Fréchet derivatives, `hasFDerivAt_H_p` uniquely determines `DpH x p m` for a.e. $x \in \mathrm{UnitCube}\,d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$. The Borel-measurability reading of `measurable_H` is an explicit author decision recorded in `docs/SPEC_CHANGES.md` and `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-BOREL`).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Passing `DpH` explicitly and constraining it via `HasFDerivAt` avoids any `fderiv` or `gradient` junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
