Verdict: PASS

## Source reconstruction (`project-lemma`)

`Periodic-Fokker-Planck-Scheme` (`vault/NumericsBase/Schemes/Periodic-Fokker-Planck-Scheme.md`) carries `sources: []` and the tag `project-lemma`. No printed source is cited (`plan.md` section 7, 22 November 2026 ruling); it is a project construction specifying the standard centred finite-difference discretization of the Fokker–Planck equation and its linearized HJB adjoint on the periodic grid $\mathbb{Z}/N$ ($N \ge 1$, mesh size $h$, time step $\Delta t$), together with the 1D Crank–Nicolson (midpoint) time step, discrete moments, and 2D Strang splitting (`lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean:38-105`).

## Definition verdicts (all 13 definitions in `NumericsBase.Schemes`)

Checked against `vault/NumericsBase/Schemes/Periodic-Fokker-Planck-Scheme.md` and `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean:38-105`:

1. **Body:** Every definition matches the prose formulas verbatim:
   - `periodicCentralDiff h U i = (U (i + 1) - U (i - 1)) / (2 * h)` (`(D^c U)_i`).
   - `periodicLaplacian h U i = (U (i + 1) - 2 * U i + U (i - 1)) / h ^ 2` (`(\Delta_h U)_i`).
   - `periodicGridViscosity h ν b = max ν (h * |b| / 2)`.
   - `periodicHJBOp h ν b U i = -ν i * periodicLaplacian h U i - b i * periodicCentralDiff h U i`.
   - `periodicFPOp h ν b m i = -periodicLaplacian h (fun j => ν j * m j) i + periodicCentralDiff h (fun j => b j * m j) i`.
   - `periodicFPMatrix h ν b` sums the three diagonal/subdiagonal/superdiagonal `if` terms separately, so when $N = 1$ or $N = 2$ (where `i + 1` or `i - 1` can coincide with `i` or each other), the coefficients accumulate identically to `periodicFPOp`.
   - `periodicGridNode xMin h i = xMin + h * (i.val : ℝ)`.
   - `periodicMass`, `periodicFirstMoment`, `periodicSecondMoment`, `periodicMass2D`, `IsPeriodicFPMidpointStep`, and `IsPeriodicStrangStep2D` match `## Statement` word for word.
2. **Carrier / type:** Periodic grid functions have type `ZMod N → ℝ`, matrices have type `Matrix (ZMod N) (ZMod N) ℝ`, 2D grids have type `ZMod N → ZMod N → ℝ`, with `[NeZero N]` (`N ≥ 1`) required on all sum-based observables (`periodicMass`, `periodicFirstMoment`, `periodicSecondMoment`, `periodicMass2D`) so the sum runs over a nonempty grid.
3. **Well-definedness independent of representatives:** Every difference operator, HJB/FP operator, matrix, mass, midpoint step, and Strang step depends only on the ring structure of `ZMod N`, hence is completely representative-independent. Only `periodicGridNode xMin h i` uses the canonical representative `i.val ∈ {0, ..., N - 1}` (when $N \ge 1$) and is explicitly non-periodic; both `## Statement` and `## Fidelity` prominently disclose this.
4. **Characterization vs. mere consistency:** Each Lean definition gives the exact defining formula or step predicate characterizing the scheme on the intended regime $N \ge 1, h \ne 0, \Delta t \ne 0$.
5. **Arbitrary choice / junk values:** None of the 13 definitions use `Classical.choose`. Total division in `ℝ` yields `0` at `h = 0` or `Δt = 0`: at `h = 0`, all operators, matrix entries, masses, and moments evaluate to `0`; at `Δt = 0`, `(m1 i - m0 i) / 0 = 0`, decoupling `m1` from `m0`. Both junk regimes (including the explicit `N = 3, Δt = 0` mass jump witness from `0` to `6`) are explicitly documented in the dedicated paragraph **"The intended regime and the value at zero"** and in `## Fidelity`. Outside `N ≥ 1`, `ZMod 0` would make `i.val` equal `Int.natAbs i`, while every mass/moment and every theorem in `[[Periodic-Fokker-Planck-Midpoint-Scheme]]` enforces `[NeZero N]`.

## Statement comparison and coherence

- **Match:** Exact correspondence between `vault/NumericsBase/Schemes/Periodic-Fokker-Planck-Scheme.md` and `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean:38-105`.
- **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Periodic-Fokker-Planck-Scheme`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{N : ℕ}` | ruled (plan.md section 7) | Grid size parameter for $\mathbb{Z}/N$ across all grid operators, nodes, moments, and step predicates in this `project-lemma`. |
| `[NeZero N]` | ruled (plan.md section 7) | Enforces $N \ge 1$ on `periodicMass`, `periodicFirstMoment`, `periodicSecondMoment`, `periodicMass2D`. |
| `(h : ℝ)` | ruled (plan.md section 7) | Spatial mesh step $h \in \mathbb{R}$ (intended $h \ne 0$; total division gives `0` at $h = 0$ as disclosed). |
| `(Δt : ℝ)` | ruled (plan.md section 7) | Time step $\Delta t \in \mathbb{R}$ in `IsPeriodicFPMidpointStep` and `IsPeriodicStrangStep2D` (intended $\Delta t \ne 0$). |
| `(xMin : ℝ)` | ruled (plan.md section 7) | Left grid origin $x_{\min}$ in `periodicGridNode`, `periodicFirstMoment`, and `periodicSecondMoment`. |
| `(U : ZMod N → ℝ)` | ruled (plan.md section 7) | Periodic scalar test/value function in `periodicCentralDiff`, `periodicLaplacian`, `periodicHJBOp`. |
| `(i : ZMod N)` | ruled (plan.md section 7) | Grid index in `ZMod N` at which operators and `periodicGridNode` are evaluated. |
| `(ν b : ℝ)` / `(ν b : ZMod N → ℝ)` | ruled (plan.md section 7) | Scalar (`periodicGridViscosity`) or grid-valued (`periodicHJBOp`, `periodicFPOp`, `periodicFPMatrix`, `IsPeriodicFPMidpointStep`) viscosity $\nu$ and drift $b$. |
| `(m : ZMod N → ℝ)` / `(m : ZMod N → ZMod N → ℝ)` | ruled (plan.md section 7) | 1D (`periodicFPOp`, `periodicMass`, moments) or 2D (`periodicMass2D`) grid density $m$. |
| `(m0 mHalf m1 : ZMod N → ℝ)` | ruled (plan.md section 7) | Initial, midpoint, and next-step 1D densities in `IsPeriodicFPMidpointStep`. |
| `(ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ)` | ruled (plan.md section 7) | Coordinatewise viscosity/drift fields and intermediate/endpoint 2D densities in `IsPeriodicStrangStep2D`. |
