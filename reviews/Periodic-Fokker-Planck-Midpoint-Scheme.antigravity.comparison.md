Verdict: PASS

## Source reconstruction (`project-lemma`)

`Periodic-Fokker-Planck-Midpoint-Scheme` (`vault/NumericsBase/Schemes/Periodic-Fokker-Planck-Midpoint-Scheme.md`) carries `sources: []` and the tag `project-lemma`. No printed source is cited (`plan.md` section 7, 22 November 2026 ruling); it collects 15 standard results and nontriviality witnesses for the 1D periodic centred Fokker–Planck midpoint scheme and 2D Strang splitting defined in `[[Periodic-Fokker-Planck-Scheme]]` (`Challenges/NumericsBase/Schemes/PeriodicFokkerPlanck.lean:29-158`).

## Proof sketch (all 15 theorems)

1. **Adjointness and matrix representation (`periodicFPMatrix_mulVec`, `periodicFPOp_adjoint`, `sum_periodicFPOp`, `sum_col_periodicFPMatrix`):** Expanding `periodicFPMatrix h ν b *ᵥ m` gives the coefficients `(2 ν i / h^2) m i + (-ν (i+1)/h^2 + b(i+1)/(2h)) m (i+1) + (-ν (i-1)/h^2 - b(i-1)/(2h)) m (i-1) = -Δₕ(ν m)_i + Dᶜ(b m)_i = periodicFPOp h ν b m i` (which holds identically for all $N \ge 1$, including wrap-around collisions at $N = 1, 2$, and holds as $0 = 0$ at $h = 0$). Shifting indices `i ↦ i ± 1` on `ZMod N` shows `∑ i, U i * periodicFPOp h ν b m i = ∑ i, periodicHJBOp h ν b U i * m i`. Setting $U \equiv 1$ (whose centred and second differences vanish) gives `∑ i, periodicFPOp h ν b m i = 0`, and specializing `m` to indicator vectors `δ_j` gives zero column sums `∑ i, periodicFPMatrix h ν b i j = 0`.
2. **Mass conservation (`IsPeriodicFPMidpointStep.mass_eq`):** For `hΔt : Δt ≠ 0`, the step equation gives `m1 i - m0 i = -Δt * periodicFPOp h ν b mHalf i`, so summing over `i : ZMod N` gives `h ∑ m1 = h ∑ m0` (holding trivially as `0 = 0` at `h = 0`).
3. **Positivity (`periodicGridViscosity_peclet`, `IsPeriodicFPMidpointStep.half_nonneg`, `IsPeriodicFPMidpointStep.nonneg`):** `h * |b| / 2 ≤ max ν (h * |b| / 2)` is immediate. For `0 < h`, `0 < Δt`, and Péclet `h * |b j| / 2 ≤ ν j`, let $A = I + \frac{\Delta t}{2} \mathrm{matrix}(L_{FP})$. Its off-diagonal entries $(i \ne j)$ have sign from $-\nu_j / h^2 \pm b_j / (2h) \le 0$ by Péclet (or sums thereof for $N \le 2$), and every column sum is $1 > 0$. Applying the Z-matrix comparison theorem (`IsZMatrixWithMargin.inv_nonneg`) to $A^T$ yields `0 ≤ mHalf` from `A *ᵥ mHalf = m0 ≥ 0`. Then `m1 = mHalf - (Δt / 2) L_FP mHalf` expands as nonnegative combinations of `mHalf` under Péclet and CFL `Δt * ν j / h ^ 2 ≤ 1`.
4. **Moment exactness and balances (`periodicCentralDiff_laplacian_quad_interior`, `firstMoment_balance`, `secondMoment_balance`):** For $h \ne 0$ and $i \ne 0, -1$ in `ZMod N`, the representatives satisfy `(i + 1).val = i.val + 1` and `(i - 1).val = i.val - 1`, so `Dᶜ x = 1`, `Δₕ x = 0`, `Dᶜ(x^2) = 2x`, and `Δₕ(x^2) = 2`. Using `m1 - m0 = -Δt L_FP mHalf`, adjointness moves `L_FP` onto $x$ or $x^2$, and `hbnd : mHalf 0 = 0 ∧ mHalf (-1) = 0` eliminates the two wrap-around boundary nodes where exactness fails.
5. **Strang splitting (`IsPeriodicStrangStep2D.mass_eq`, `IsPeriodicStrangStep2D.nonneg`):** Applies 1D mass conservation and 1D positivity sequentially along columns (step $\Delta t / 2$), rows (step $\Delta t$), and columns (step $\Delta t / 2$). `mass_eq` assumes both `h ≠ 0` and `Δt ≠ 0`, matching `## Statement` item 5.
6. **Explicit witnesses (`periodicFPMidpointStep_witness_positive`, `periodicFPMidpointStep_witness_moments`):** Explicitly evaluate both steps on `ZMod 5` with $h = 1, \Delta t = 1/4$: `(1,2,4,2,1)/10` gives strictly positive `m0 ≠ m1` of mass `1`, and `δ₂` gives nonzero moment rates `1` and `2`.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/NumericsBase/Schemes/Periodic-Fokker-Planck-Midpoint-Scheme.md`):** States every hypothesis explicitly, distinguishes `h = 0` triviality in items 1–2 from `h > 0` in positivity and `h ≠ 0` in moments and Strang splitting, explains why `hbnd : mHalf 0 = 0 ∧ mHalf (-1) = 0` is needed, and lists both Lean witness theorems.
- **Challenge (`Challenges/NumericsBase/Schemes/PeriodicFokkerPlanck.lean:29-158`):** Declares all 15 theorems matching the note (`periodicFPMatrix_mulVec`, `periodicFPOp_adjoint`, `sum_periodicFPOp`, `sum_col_periodicFPMatrix`, `IsPeriodicFPMidpointStep.mass_eq`, `periodicGridViscosity_peclet`, `IsPeriodicFPMidpointStep.half_nonneg`, `IsPeriodicFPMidpointStep.nonneg`, `periodicCentralDiff_laplacian_quad_interior`, `IsPeriodicFPMidpointStep.firstMoment_balance`, `IsPeriodicFPMidpointStep.secondMoment_balance`, `IsPeriodicStrangStep2D.mass_eq`, `IsPeriodicStrangStep2D.nonneg`, `periodicFPMidpointStep_witness_positive`, `periodicFPMidpointStep_witness_moments`).
- **Constants and witnesses:** None of the 15 theorems contain existential witnesses or hidden constants.
- **Match:** Exact match between note and Lean challenge statements.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Directly machine-verified by the two explicit witness theorems `periodicFPMidpointStep_witness_positive` and `periodicFPMidpointStep_witness_moments` on `ZMod 5`.
- **Junk values:** Total division `x / 0 = 0` in `ℝ` makes items 1–2 hold as `0 = 0` at `h = 0`, which is thoroughly disclosed in `## Statement` and `## Fidelity`. Item 2 enforces `Δt ≠ 0`; items 3 and 5 positivity enforce `0 < h`, `0 < Δt`; items 4 and 5 mass enforce `h ≠ 0`, `Δt ≠ 0`. All finite-grid sums use `[NeZero N]`.
- **Coherence:** No mechanical statement warnings (only the expected claimed-task warning on this unlanded branch).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{N : ℕ}` | ruled (plan.md section 7) | Grid size for `ZMod N` across all theorems in this `project-lemma`. |
| `[NeZero N]` | ruled (plan.md section 7) | Enforces $N \ge 1$ so `ZMod N` sums run over a nonempty grid. |
| `(h : ℝ)` / `{h : ℝ}` | ruled (plan.md section 7) | Spatial mesh step `h`. |
| `(hh : h ≠ 0)` / `(hh : 0 < h)` | ruled (plan.md section 7) | Nonzero or positive mesh hypothesis in exactness, moment balances, Strang splitting, and positivity. |
| `(Δt : ℝ)` / `{Δt : ℝ}` | ruled (plan.md section 7) | Time step length `Δt`. |
| `(hΔt : Δt ≠ 0)` / `(hΔt : 0 < Δt)` | ruled (plan.md section 7) | Nonzero or positive step hypothesis avoiding the $\Delta t = 0$ decoupling. |
| `(xMin : ℝ)` | ruled (plan.md section 7) | Grid origin for `periodicGridNode`, first moment, and second moment. |
| `(ν b : ℝ)` / `(ν b : ZMod N → ℝ)` | ruled (plan.md section 7) | Scalar (`periodicGridViscosity_peclet`) or grid viscosity $\nu$ and drift $b$. |
| `(U m : ZMod N → ℝ)` | ruled (plan.md section 7) | Test and density grid functions on `ZMod N`. |
| `(j : ZMod N)` / `{i : ZMod N}` | ruled (plan.md section 7) | Column index in `sum_col_periodicFPMatrix` and interior node in `periodicCentralDiff_laplacian_quad_interior`. |
| `(hi0 : i ≠ 0)`, `(hi1 : i ≠ (-1 : ZMod N))` | ruled (plan.md section 7) | Excludes the two wrap-around boundary nodes where `i.val ± 1` fails. |
| `{m0 mHalf m1 : ZMod N → ℝ}` | ruled (plan.md section 7) | Initial, midpoint, and endpoint 1D densities. |
| `(hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)` | ruled (plan.md section 7) | 1D midpoint time-step relation. |
| `(hPec : ∀ j, h * \lvert b j \rvert / 2 ≤ ν j)` | ruled (plan.md section 7) | Discrete Péclet condition ensuring Z-matrix off-diagonal nonpositivity. |
| `(hCFL : ∀ j, Δt * ν j / h ^ 2 ≤ 1)` | ruled (plan.md section 7) | Discrete CFL condition for full-step nonnegativity. |
| `(hm0 : ∀ i, 0 ≤ m0 i)` / `(hm0 : ∀ i j, 0 ≤ m0 i j)` | ruled (plan.md section 7) | Nonnegativity of initial density `m0`. |
| `(hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod N) = 0)` | ruled (plan.md section 7) | Vanishing of midpoint density at the two wrap-around nodes in moment balances. |
| `{ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ}` | ruled (plan.md section 7) | Coefficient fields and intermediate/endpoint 2D densities in `IsPeriodicStrangStep2D`. |
| `(hstep : IsPeriodicStrangStep2D h Δt ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3)` | ruled (plan.md section 7) | 2D Strang-splitting step hypothesis. |
| `(hPec1 : ∀ i j, h * \lvert b₁ i j \rvert / 2 ≤ ν₁ i j)`, `(hPec2 : ∀ i j, h * \lvert b₂ i j \rvert / 2 ≤ ν₂ i j)`, `(hPec1' : ∀ i j, h * \lvert b₁' i j \rvert / 2 ≤ ν₁' i j)` | ruled (plan.md section 7) | Substep Péclet conditions in `IsPeriodicStrangStep2D.nonneg`. |
| `(hCFL1 : ∀ i j, (Δt / 2) * ν₁ i j / h ^ 2 ≤ 1)`, `(hCFL2 : ∀ i j, Δt * ν₂ i j / h ^ 2 ≤ 1)`, `(hCFL1' : ∀ i j, (Δt / 2) * ν₁' i j / h ^ 2 ≤ 1)` | ruled (plan.md section 7) | Substep CFL conditions in `IsPeriodicStrangStep2D.nonneg`. |
