# Report: MFG-SECOND-ORDER-ENERGY

## Summary of What Was Stated and Proved

Both target propositions from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016; `GPV`, PDF page offset `0`), were stated in `docs/proposals/MFG-SECOND-ORDER-ENERGY.md` and proved in full without `sorry`, custom axioms, or metaprogramming:

1. **`MFG.TimeDependentExistence.timeDependent_second_order_energy_bound`** (`lean/MFG/TimeDependentExistence/SecondOrderEnergy.lean`, `GPV` Proposition 6.10, printed p. 65):
   - For horizon $T > 0$ and smooth periodic data `V uT m0 : SmoothPeriodic d` with $\int_{(0,1]^d} m_0 = 1$, there exists a constant $C > 0$ (quantified before $\varepsilon$, $F$, and $(u, m)$, hence independent of the solution as well as $\varepsilon$ and $F$) such that for every $\varepsilon \in \mathbb{R}$, every local coupling $F \in C^\infty((0, \infty))$ (`ContDiffOn ℝ ∞ F (Ioi 0)`), and every smooth spatially $\mathbb{Z}^d$-periodic pair $(u, m)$ with $m > 0$ solving `(6.2)`–`(6.3)` on $[0, T] \times \mathbb{R}^d$,
     $$
     \int_0^T \int_{(0,1]^d} \Bigl(|D^2 u(t,x)|^2\, m(t,x) + F'(m(t,x))\,|Dm(t,x)|^2\Bigr)\,dx\,dt
     \le C + C \int_{(0,1]^d} |u(0, x)|\,dx.
     $$
   - Proved via the Euclidean Bochner identity $\Delta(\tfrac{1}{2}|Du|^2) = |D^2 u|^2 + Du \cdot D\Delta u$, mixed time-space and spatial Schwarz symmetry (`ContDiffAt.isSymmSndFDerivAt`), periodic integration by parts on `euclideanCell d`, parametric differentiation under the cell integral, mass conservation $\int_{(0,1]^d} m(t, x)\,dx = 1$, and explicit supremum bounds on $\Delta V$, $\Delta u_T$, and $\Delta m_0$.

2. **`MFG.Potential.hamiltonian_energy_conservation`** (`lean/MFG/Potential/EnergyConservation.lean`, `GPV` Proposition 6.14, printed p. 67):
   - For smooth $H(x, p)$ that is $\mathbb{Z}^d$-periodic in $x$, smooth $\Phi : \mathbb{R} \to \mathbb{R}$, and smooth spatially $\mathbb{Z}^d$-periodic $(u, m)$ solving `(6.15)` on $[0, T] \times \mathbb{R}^d$, the Hamiltonian energy integral
     $$
     s \longmapsto \int_{(0,1]^d} \Bigl(H(x, Du(s,x))\,m(s,x) - \Phi(m(s,x)) + \varepsilon\, Du(s,x)\cdot Dm(s,x)\Bigr)\,dx
     $$
     satisfies `HasDerivAt (...) 0 t` for every $t \in [0, T]$.
   - Stated with `HasDerivAt ... 0 t` rather than bare `deriv ... t = 0` so differentiability in time of the spatial integral is certified directly instead of holding vacuously where `deriv` defaults to `0`.

## What Mathlib and the Library Already Had

- **`AnalysisBase.Domains` (`Torus.lean`, `TorusModel.lean`, `TorusWeakDerivative.lean`):** `euclideanCell`, `IsPeriodic`, `IsPeriodic.partialDeriv`, `SmoothPeriodic`, `partialDeriv`, `integrableOn_euclideanCell`, `integral_partialDeriv_eq_zero`, `periodic_cell_integration_by_parts`, and `continuous_boundedOn_cell`.
- **Mathlib:** `ContDiffAt.isSymmSndFDerivAt` (symmetry of second Fréchet derivatives), `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (Leibniz differentiation under a Bochner integral), `contDiffOn_infty_iff_deriv_of_isOpen`, `ContDiffOn.comp_contDiff`, and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
- Neither Proposition 6.10 nor Proposition 6.14 existed in Mathlib or `lean/`.

## What Is Left Out

Nothing from the packet was left out.

## New Definitions Needing Owner Approval

None. All PDE hypotheses are stated explicitly as pointwise identities, and the only internal convenience definition (`private def laplacian` in `SecondOrderEnergy.lean`) is `private`.

## Uncertainties / Fidelity Choices

- In Proposition 6.10, `V`, `uT`, and `m0` are typed as `SmoothPeriodic d` (`C^\infty` periodic functions), matching the classical-solution framework on printed p. 61 of `GPV` (and noting that $u(T, \cdot) = u_T$, $m(0, \cdot) = m_0$ for smooth $u, m$ forces $u_T, m_0 \in C^\infty$), while the constant $C$ constructed in the proof depends only on $C^2$ bounds (`ΔV`, `ΔuT`, `Δm0`).
- Sign/monotonicity assumptions not used in the proofs ($\varepsilon \ge 0$ and $F' \ge 0$ in Proposition 6.10; $\varepsilon \ge 0$, $m > 0$, and monotonicity of $\Phi$ in Proposition 6.14) are omitted, making both statements strictly more general and avoiding unused-hypothesis warnings.

## Verification

- `lake build MFG.TimeDependentExistence.SecondOrderEnergy MFG.Potential.EnergyConservation check_axioms`: passed.
- `lake exe check_axioms MFG.TimeDependentExistence.SecondOrderEnergy`: `OK (225 declarations)`.
- `lake exe check_axioms MFG.Potential.EnergyConservation`: `OK (205 declarations)`.
- `python3 tools/mfg.py check`: passed.
