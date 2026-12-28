# Fidelity audit: `Power-Growth-Regularity-H1`

- **Note:** `vault/MFG/Systems/Power-Growth-Regularity-H1.md`
- **Lean declarations (2):** `MFG.Systems.PowerGrowth.RegularityH`, `RegularityH.mk` (`lean/MFG/Spec/Systems/PowerGrowth.lean:81–94`)
- **Challenge:** none (library specification `Prop` structure in `Spec/`)
- **Fingerprint:** `b994ecea2e08fb41001193f8a3b3d691a7e219128123c244ef7586d4ae075797`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section 2.1 Notation, line 367, and hypothesis `(H1)` `a:regularityH`, lines 379–381), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 367 and 379–381):
- **Hypothesis `(H1)` (`a:regularityH`):** $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ is a measurable function such that, for a.e. $x \in \mathbb{T}^d$, $(p, m) \mapsto H(x, p, m)$ and its momentum gradient $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$ (presupposing that the $p$-gradient $D_p H(x, p, m) \in \mathbb{R}^d$ exists on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x \in \mathbb{T}^d$).

## Binder and hypothesis audit

Every parameter of `RegularityH` and every field of `RegularityH.mk` (`lean/MFG/Spec/Systems/PowerGrowth.lean:81–94`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$, lifted via `Point d = Fin d → ℝ`. |
| `H` | `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ lifted from $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$ to $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$. |
| `DpH` | `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$, required to be the actual momentum derivative by `hasFDerivAt_H_p`. |
| `periodic_H` | `∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | source | Encodes the spatial domain $\mathbb{T}^d$ of $H$ for $m > 0$ via $\mathbb{Z}^d$-periodicity on $\mathbb{R}^d$. |
| `measurable_H` | `Measurable (fun xpm : Point d × Point d × {m : ℝ // 0 < m} => ...)` | source | Joint Borel/product measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `continuous_H_pm` | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => H x p m)` on the open half-space `0 < m` | source | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x \in [0, 1)^d$ from `(H1)`. |
| `hasFDerivAt_H_p` | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (dotFunctional (DpH x p m)) p` | source | Asserts genuine Fréchet differentiability of $q \mapsto H(x, q, m)$ at every $(p, m) \in \mathbb{R}^d \times (0, \infty)$ with gradient `DpH x p m` (norm-independent on finite-dimensional $\mathbb{R}^d$). |
| `continuous_DpH_pm` | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => DpH x p m)` on the open half-space `0 < m` | source | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x \in [0, 1)^d$ from `(H1)`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - Bundles the exact five conditions of `(H1)` on the coordinate-space lift: $\mathbb{Z}^d$-periodicity of $H$ for $m > 0$, product measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$, a.e. continuity of $H(x, \cdot, \cdot)$ and $D_p H(x, \cdot, \cdot)$ on the open set $\mathbb{R}^d \times (0, \infty)$, and a.e. Fréchet differentiability `HasFDerivAt` linking `DpH` to `H`. Because `{pm : Point d × ℝ | 0 < pm.2}` is open and all five fields guard on `0 < m`, values of `H` and `DpH` at `m ≤ 0` play no role.
2. **Carrier / type — PASS:**
   - `RegularityH H DpH : Prop` over `Point d = Fin d → ℝ` and `cubeMeasure d`, matching `Power-Growth-Coordinate-Setting`.
3. **Well-defined independently of representatives — PASS:**
   - `periodic_H` ensures $H(\cdot, p, m)$ descends canonically to $\mathbb{T}^d$ for $m > 0$; continuity and differentiability are quantified `∀ᵐ x ∂cubeMeasure d` on the fundamental cell `[0, 1)^d`; Fréchet differentiability with derivative `dotFunctional (DpH x p m)` is independent of the choice of equivalent norm on $\mathbb{R}^d$.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of FGU 2025 hypothesis `(H1)` (`a:regularityH`), with `(H2)` and `(H3)` cleanly omitted here because they are proved as theorems under monotonicity and power-growth bounds (`tendsto_hamiltonian_zero`, `tendsto_flux_zero`). Satisfiable ($H(x, p, m) = \frac{1}{2}\lvert p \rvert_2^2 - m$, $D_p H = p$) and falsifiable ($H(x, p, m) = \lvert p_1 \rvert$ for $d \ge 1$ fails `hasFDerivAt_H_p` at $p = 0$).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, `fderiv` fallback, division, integral, or `sSup`/`sInf` occurs. Using `HasFDerivAt` instead of `fderiv` guarantees a non-differentiable Hamiltonian fails `RegularityH` rather than silently receiving derivative `0`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Regularity-H1.md` matches all five fields accurately, specifies the Borel/trace measurable structure of item 2, links `[[Power-Growth-Coordinate-Setting]]`, and correctly notes that `(H2)` and `(H3)` are proved rather than assumed.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Regularity-H1`.
