# Report: `LAPLACE-TAUCETI-INTERFACE`

## 1. Summary Table of Results and Verdicts

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2 (printed pp. 21–44,
PDF pp. 37–60). Full mathematical statements, character-for-character Lean signatures, and
hypothesis-by-hypothesis comparisons are in `docs/proposals/LAPLACE-TAUCETI-INTERFACE.md`.

### `lean/PDEBase/Interface/Harmonic.lean` (`namespace PDEBase.Elliptic`)

| Evans §2.2 Item | Restated Declaration (`PDEBase.Elliptic.*`) | Upstream Declaration | Verdict |
|---|---|---|---|
| Theorem 2 (p. 25), sphere mean-value formula | `harmonic_average_toSphere_eq` | `InnerProductSpace.HarmonicOnNhd.average_toSphere_eq` (`TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean`) | **more general** |
| Theorem 2 (p. 25), ball mean-value formula | `harmonic_setAverage_ball_eq` | `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq` (`TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean`) | **more general** |
| Theorem 3 (p. 26), converse to mean-value property | `harmonicOnNhd_of_setAverage_ball_eq` | `TauCeti.harmonicOnNhd_of_setAverage_ball_eq` (`TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Converse.lean`) | **narrower** |
| Theorem 4(i) (p. 27), maximum on boundary | `exists_mem_frontier_isMaxOn_of_harmonicOnNhd` | `TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd` (`TauCeti/Analysis/InnerProductSpace/Laplacian/Comparison.lean`) | **narrower** |
| Theorem 4(ii) (p. 27), strong maximum principle | `eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen` | `TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen` (`TauCeti/Analysis/InnerProductSpace/Laplacian/StrongMaximumPrinciple.lean`) | **more general** |
| Theorem 5 (p. 28), Dirichlet uniqueness | `eqOn_of_laplacian_eqOn_of_eqOn_frontier` | `TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier` (`TauCeti/Analysis/InnerProductSpace/Laplacian/Comparison.lean`) | **narrower** |
| Theorem 8 (p. 30), Liouville's theorem | `bounded_harmonic_on_complex_plane_is_constant` | `InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant` (`Mathlib/Analysis/Complex/Harmonic/Liouville.lean`) | **narrower** |
| Theorem 11 (p. 32), Harnack's inequality | `harnack_inequality` | `IsCompact.harnack_inequality` (`TauCeti/Analysis/PDE/Harnack/Basic.lean`) | **narrower** |

### `lean/PDEBase/Interface/Potential.lean` (`namespace PDEBase.Elliptic`)

| Evans §2.2 Item | Restated Declaration (`PDEBase.Elliptic.*`) | Upstream Declaration | Verdict |
|---|---|---|---|
| Fundamental solution (p. 22), $n \ge 3$ | `newtonianKernel` (`abbrev`) | `TauCeti.newtonianKernel` (`TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Basic.lean`) | **narrower** |
| Fundamental solution harmonic off $0$ (p. 22), $n \ge 3$ | `harmonicOnNhd_newtonianKernel` | `TauCeti.harmonicOnNhd_newtonianKernel` (`TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Basic.lean`) | **narrower** |
| Fundamental solution (p. 22), $n = 2$ on $\mathbb{C}$ | `planarNewtonianKernel` (`abbrev`) | `TauCeti.planarNewtonianKernel` (`TauCeti/Analysis/PDE/FundamentalSolution/Planar/Basic.lean`) | **narrower** |
| Fundamental solution harmonic off $0$ (p. 22), $n = 2$ on $\mathbb{C}$ | `harmonicOnNhd_planarNewtonianKernel` | `TauCeti.harmonicOnNhd_planarNewtonianKernel` (`TauCeti/Analysis/PDE/FundamentalSolution/Planar/Basic.lean`) | **narrower** |
| Theorem 1(i) (p. 23), $C^k$ regularity on $\mathbb{R}^n$ | `contDiff_newtonianKernel_convolution` | `TauCeti.contDiff_newtonianKernel_convolution` (`TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Potential.lean`) | **narrower** |
| Theorem 1(ii) (p. 23), $-\Delta u = f$ for $n \ge 3$ | `laplacian_newtonianKernel_convolution` | `TauCeti.laplacian_newtonianKernel_convolution` (`TauCeti/Analysis/PDE/FundamentalSolution/Euclidean/Potential.lean`) | **narrower** |
| Theorem 1(i) (p. 23), $C^k$ regularity on $\mathbb{C}$ | `contDiff_planarNewtonianKernel_convolution` | `TauCeti.contDiff_planarNewtonianKernel_convolution` (`TauCeti/Analysis/PDE/FundamentalSolution/Planar/Potential.lean`) | **narrower** |
| Theorem 1(ii) (p. 23), $-\Delta u = f$ on $\mathbb{C}$ | `laplacian_planarNewtonianKernel_convolution` | `TauCeti.laplacian_planarNewtonianKernel_convolution` (`TauCeti/Analysis/PDE/FundamentalSolution/Planar/Potential.lean`) | **narrower** |
| Half-space Poisson kernel (p. 37) | `halfSpacePoissonKernel` (`abbrev`) | `TauCeti.halfSpacePoissonKernel` (`TauCeti/Analysis/PDE/GreenFunction/HalfSpace.lean`) | **more general** |
| Half-space Poisson integral (p. 37) | `halfSpacePoissonIntegral` (`abbrev`) | `TauCeti.halfSpacePoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/HalfSpace.lean`) | **more general** |
| Theorem 14(i)–(ii) (p. 37), half-space harmonicity | `harmonicOnNhd_halfSpacePoissonIntegral` | `TauCeti.harmonicOnNhd_halfSpacePoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/HalfSpace.lean`) | **narrower** |
| Theorem 14(iii) (p. 37), half-space boundary limit | `tendsto_halfSpacePoissonIntegral` | `TauCeti.tendsto_halfSpacePoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/HalfSpace.lean`) | **more general** |
| Unit-ball Poisson kernel (pp. 40–41) | `ballPoissonKernel` (`abbrev`) | `TauCeti.ballPoissonKernel` (`TauCeti/Analysis/PDE/GreenFunction/Ball.lean`) | **narrower** |
| Unit-ball Poisson integral (pp. 40–41) | `ballPoissonIntegral` (`abbrev`) | `TauCeti.ballPoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean`) | **narrower** |
| Theorem 15(i)–(ii) (p. 41), unit-ball harmonicity | `harmonicOnNhd_ballPoissonIntegral` | `TauCeti.harmonicOnNhd_ballPoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean`) | **narrower** |
| Theorem 15(iii) (p. 41), unit-ball boundary limit | `tendsto_ballPoissonIntegral` | `TauCeti.tendsto_ballPoissonIntegral` (`TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean`) | **narrower** |

---

## 2. TauCeti Modules Imported

All imported TauCeti modules were already compiled in the read-only shared store
(`.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/`).

- In `lean/PDEBase/Interface/Harmonic.lean` (5 TauCeti modules + `Mathlib`):
  1. `TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic`
  2. `TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse`
  3. `TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison`
  4. `TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple`
  5. `TauCeti.Analysis.PDE.Harnack.Basic`
  *(Note: `bounded_harmonic_on_complex_plane_is_constant` is restated directly from `Mathlib`,
  specifically `Mathlib.Analysis.Complex.Harmonic.Liouville`, with no TauCeti import.)*

- In `lean/PDEBase/Interface/Potential.lean` (4 TauCeti modules + `Mathlib`):
  1. `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential`
     *(publicly re-exports `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic`)*
  2. `TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential`
     *(publicly re-exports `TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic`)*
  3. `TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace`
     *(publicly re-exports `TauCeti.Analysis.PDE.GreenFunction.HalfSpace`)*
  4. `TauCeti.Analysis.PDE.PoissonIntegral.Ball`
     *(publicly re-exports `TauCeti.Analysis.PDE.GreenFunction.BoundaryConcentration` and
     `TauCeti.Analysis.PDE.GreenFunction.Ball`)*

---

## 3. What Is Narrower or Absent, and Non-Vacuity / Edge-Case Findings

None of the 10 Evans items is completely **absent**, and no restated declaration suffers from a
false or vacuous statement due to fallback derivatives (`fderiv = 0`) or fallback integrals
(`∫ = 0`). The exact gaps where upstream results are **narrower** (or degenerate in edge
dimensions) are:

1. **Theorem 3 (p. 26), Converse to the mean-value property (`narrower`):**
   TauCeti weakens regularity from $C^2(U)$ to `ContinuousOn u U` and radius quantification to
   `∃ᶠ r in 𝓝[>] 0`, **but** assumes the **solid-ball** mean-value identity
   `⨍ y in ball x r, u y ∂μ = u x`, whereas Evans Theorem 3 assumes the **spherical** mean-value
   identity $u(x) = \fint_{\partial B(x, r)} u\,dS$ on every closed ball $B(x, r) \subset U$.
   TauCeti has no standalone converse from spherical averages.
2. **Theorem 4(i) (p. 27) and Theorem 5 (p. 28), Compact-set boundary maximum and Dirichlet
   uniqueness (`narrower`):**
   `exists_mem_frontier_isMaxOn_of_harmonicOnNhd` and `eqOn_of_laplacian_eqOn_of_eqOn_frontier`
   take a compact set `K` and require harmonicity / $C^2$ equal-Laplacian hypotheses on
   `interior K`. For regular bounded open domains ($U = \operatorname{int}(\overline{U})$),
   setting $K = \overline{U}$ recovers Evans's statements. For non-regular bounded open sets
   $U \subsetneq \operatorname{int}(\overline{U})$ (e.g., a punctured or slit ball), `interior (closure U)`
   is strictly larger than $U$, so the compact-set theorem does not apply directly to $K = \overline{U}$.
   (Note that `PDEBase.Elliptic.weak_maximum_principle` and
   `PDEBase.Elliptic.classical_dirichlet_uniqueness` in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`
   already cover arbitrary bounded nonempty open $U \subset \mathbb{R}^n$ for $n \ge 1$. Also note
   that `[Nontrivial E]` ($n \ge 1$) is necessary: at $n = 0$, $U = \mathbb{R}^0 = \{0\}$ has
   $\partial U = \emptyset$.)
3. **Theorem 8 (p. 30), Liouville's theorem (`narrower`):**
   Mathlib proves bounded Liouville **only on the complex plane $\mathbb{C}$ ($n = 2$)**
   (`InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant`). Neither Mathlib nor TauCeti
   states Liouville's theorem for bounded harmonic functions on `EuclideanSpace ℝ (Fin n)` or a
   general finite-dimensional inner product space $E$: TauCeti proves Nelson's local Lipschitz bound
   `InnerProductSpace.HarmonicOnNhd.norm_sub_le_of_norm_le` (`Harmonic/Decay.lean`) and vanishing
   under decay at infinity `InnerProductSpace.HarmonicOnNhd.eq_zero_of_tendsto_cocompact`
   (`Laplacian/WeakMaximumPrinciple.lean`), leaving general-dimension bounded Liouville unstated.
4. **Theorem 11 (p. 32), Harnack's inequality (`narrower`):**
   `IsCompact.harnack_inequality` allows any compact $K \subseteq U$, **but** requires
   `IsPreconnected U` on the ambient open set $U$ (whereas Evans assumes connectedness of the
   subdomain $V \subset\subset U$ only, allowing $U$ to have other connected components) and states
   $0 \le C$ ($C = 0$ when $K = \emptyset$) with pairwise comparison $u(x) \le C u(y)$ rather than
   $C > 0$ and $\sup_V u \le C \inf_V u$.
5. **Fundamental solution (p. 22) and Theorem 1 (p. 23), Solving Poisson's equation (`narrower`):**
   TauCeti splits dimensions across two types instead of defining one fundamental solution on
   `EuclideanSpace ℝ (Fin n)` for all $n \ge 2$:
   - `newtonianKernel n` on `EuclideanSpace ℝ (Fin n)` is the fundamental solution **only for
     $n \ge 3$**, and `laplacian_newtonianKernel_convolution` explicitly assumes `3 ≤ n`.
     **Degeneracy note (`0⁻¹ = 0`):** At $n = 2$ (and $n = 0$), the prefactor
     `((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball 0 1))⁻¹` evaluates to `0` by division/inversion
     by zero, so `newtonianKernel 2` is identically `0`! Its docstring and proposal entry document
     this explicitly.
   - The $n = 2$ fundamental solution (`planarNewtonianKernel`) and its Poisson equation theorem
     (`laplacian_planarNewtonianKernel_convolution`) are formalized on `ℂ` rather than
     `EuclideanSpace ℝ (Fin 2)`.
6. **Theorem 14 (p. 37), Poisson's formula for the half-space (`narrower` overall):**
   While `halfSpacePoissonKernel`, `halfSpacePoissonIntegral`, and
   `tendsto_halfSpacePoissonIntegral` generalize Evans to arbitrary unit normals $v$ and bounded
   `AEStronglyMeasurable` data continuous at a single boundary point $\xi$ (with `‖v‖ = 1`
   automatically excluding $n = 0$ and `integrable_halfSpacePoissonKernel_mul` guaranteeing
   non-vacuous integrability), conclusion (i) in `harmonicOnNhd_halfSpacePoissonIntegral` proves
   only `HarmonicOnNhd` ($C^2$ and $\Delta u = 0$), **not** $C^\infty(\mathbb{R}^n_+)$ smoothness
   or a standalone $L^\infty$ bound $|u(x)| \le C$ on the half-space (TauCeti does not yet package
   $C^\infty$ smoothness of harmonic functions in general dimension).
7. **Theorem 15 (p. 41), Poisson's formula for the ball (`narrower`):**
   - TauCeti defines the explicit Poisson kernel and integral (`ballPoissonKernel`,
     `ballPoissonIntegral`, `harmonicOnNhd_ballPoissonIntegral`, `tendsto_ballPoissonIntegral`)
     **for the unit ball $B^0(0, 1)$ ($r = 1$) only**, not general radius $r > 0$ (arbitrary-radius
     balls `ball c r` have only the existential Dirichlet solvability theorem
     `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`).
   - As in Theorem 14, conclusion (i) gives `HarmonicOnNhd` ($C^2$) rather than $C^\infty$.
   - **Edge case $n = 0$:** At $n = 0$, `sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅`,
     `ballPoissonKernel 0 x y = 0` (via denominator factor `0`), and `ballPoissonIntegral g x = 0`
     (empty-domain integral); in `tendsto_ballPoissonIntegral`, the parameter `z : sphere 0 1`
     automatically forces $n \ge 1$.

---

## 4. New Definitions Requiring Owner Approval

The following **six** `abbrev` definitions in `lean/PDEBase/Interface/Potential.lean` (`namespace PDEBase.Elliptic`) are new public definitions (`abbrev`s of upstream TauCeti definitions) and require the owner's approval before notes or challenges build on them:

1. `PDEBase.Elliptic.newtonianKernel` (`abbrev` of `TauCeti.newtonianKernel`)
2. `PDEBase.Elliptic.planarNewtonianKernel` (`abbrev` of `TauCeti.planarNewtonianKernel`)
3. `PDEBase.Elliptic.halfSpacePoissonKernel` (`abbrev` of `TauCeti.halfSpacePoissonKernel`)
4. `PDEBase.Elliptic.halfSpacePoissonIntegral` (`abbrev` of `TauCeti.halfSpacePoissonIntegral`)
5. `PDEBase.Elliptic.ballPoissonKernel` (`abbrev` of `TauCeti.ballPoissonKernel`)
6. `PDEBase.Elliptic.ballPoissonIntegral` (`abbrev` of `TauCeti.ballPoissonIntegral`)

No new definitions were added in `lean/PDEBase/Interface/Harmonic.lean` (it uses Mathlib's existing
`InnerProductSpace.HarmonicOnNhd` and `InnerProductSpace.Laplacian.laplacian`).

---

## 5. Uncertainties and Open Design Questions

1. **Multi-part items with mixed generality (Items 3 and 9):**
   - For Evans Theorem 4 (Item 3), part (ii) (`eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`)
     is strictly **more general** than Evans, whereas TauCeti's harmonic frontier-attainment
     lemma for part (i) (`exists_mem_frontier_isMaxOn_of_harmonicOnNhd`) is on compact `K` and
     therefore **narrower** on non-regular bounded open domains $U \subsetneq \operatorname{int}(\overline{U})$.
     Both are restated and classified individually in `docs/proposals/LAPLACE-TAUCETI-INTERFACE.md`.
   - Similarly, for Evans Theorem 14 (Item 9), the boundary-limit theorem
     (`tendsto_halfSpacePoissonIntegral`) is **more general**, whereas the interior regularity
     statement (`harmonicOnNhd_halfSpacePoissonIntegral`) gives $C^2$ harmonicity rather than
     $C^\infty \cap L^\infty$, making the combined Theorem 14 item **narrower**.
2. **Unified `EuclideanSpace ℝ (Fin n)` vs. split `(Fin n, 3 ≤ n)` + `ℂ` for $n = 2$:**
   TauCeti separates `newtonianKernel` on `EuclideanSpace ℝ (Fin n)` ($n \ge 3$) from
   `planarNewtonianKernel` on `ℂ` ($n = 2$), and Mathlib states planar Liouville on `ℂ`. Both are
   re-exported here as thin `abbrev`/1-line restatements; when `PDEBase/Elliptic/` later proves
   general-dimension bounded Liouville or unifies the fundamental solution on
   `EuclideanSpace ℝ (Fin n)` for all $n \ge 2$, the owner may decide whether to keep the `ℂ`
   interface declarations alongside the Euclidean ones.
3. **Tooling note for future vault notes (`tools/coherence.py`):**
   In `tools/coherence.py` (`module_chapter`, line 48), `PDEBase.Interface.Harmonic` and
   `PDEBase.Interface.Potential` currently map to chapter names `"Harmonic"` and `"Potential"`
   (`parts[2]` when `parts[1] in ("Spec", "Interface")`), whereas `book/structure.toml` has chapter
   `"Elliptic"`. No vault notes are created in this task, so all coherence checks pass; before
   creating vault notes in `vault/PDEBase/Elliptic/` pointing directly to `PDEBase.Interface.*`,
   either `PDEBase/Interface/Elliptic/...` or a mapping rule in `coherence.py` will be needed.
