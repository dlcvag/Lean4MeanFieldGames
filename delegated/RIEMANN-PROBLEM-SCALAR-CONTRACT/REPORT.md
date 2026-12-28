# Report: RIEMANN-PROBLEM-SCALAR-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/Hyperbolic/`)
All ten proposed notes were written (six definitions and four theorems), all without a `challenge` field because every theorem signature references project definitions that live outside `Spec/` and `Interface/`:

- `Scalar-Conservation-Law-Integral-Solution.md` (`definition`, `PDEBase.Hyperbolic.IsIntegralSolution`)
- `Rankine-Hugoniot-Piecewise-Constant.md` (`theorem`, `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff`)
- `Scalar-Conservation-Law-Entropy-Condition.md` (`definition`, `PDEBase.Hyperbolic.SatisfiesEntropyCondition`)
- `Riemann-Problem-Initial-Data.md` (`definition`, `PDEBase.Hyperbolic.riemannInit`)
- `Riemann-Problem-Shock-Wave.md` (`definition`, `PDEBase.Hyperbolic.riemannShock`)
- `Flux-Derivative-Inverse.md` (`definition`, `PDEBase.Hyperbolic.fluxDerivInv`)
- `Riemann-Problem-Rarefaction-Wave.md` (`definition`, `PDEBase.Hyperbolic.riemannRarefaction`)
- `Flux-Derivative-Inverse-Spec.md` (`theorem`, `PDEBase.Hyperbolic.fluxDerivInv_spec`)
- `Riemann-Problem-Shock-Solution.md` (`theorem`, `PDEBase.Hyperbolic.riemann_problem_shock`)
- `Riemann-Problem-Rarefaction-Solution.md` (`theorem`, `PDEBase.Hyperbolic.riemann_problem_rarefaction`)

### Challenge files
- **None created.** Neither `Challenges/PDEBase/Hyperbolic/RankineHugoniot.{lean,json}` nor `Challenges/PDEBase/Hyperbolic/RiemannProblem.{lean,json}` was created because every theorem in both modules is blocked by definitions living outside `Spec/` and `Interface/` (and `tools/lean/CheckChallenge.lean` rejects empty `theorem_names`).

## Definitions blocking challenges

All six public definitions live in `lean/PDEBase/Hyperbolic/RankineHugoniot.lean` or `lean/PDEBase/Hyperbolic/RiemannProblem.lean` rather than under `Spec/` or `Interface/`:

1. `PDEBase.Hyperbolic.IsIntegralSolution` (in `lean/PDEBase/Hyperbolic/RankineHugoniot.lean`) — blocks:
   - `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff`
   - `PDEBase.Hyperbolic.riemann_problem_shock`
   - `PDEBase.Hyperbolic.riemann_problem_rarefaction`
2. `PDEBase.Hyperbolic.SatisfiesEntropyCondition` (in `lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — blocks:
   - `PDEBase.Hyperbolic.riemann_problem_shock`
   - `PDEBase.Hyperbolic.riemann_problem_rarefaction`
3. `PDEBase.Hyperbolic.riemannInit` (in `lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — blocks:
   - `PDEBase.Hyperbolic.riemann_problem_shock`
   - `PDEBase.Hyperbolic.riemann_problem_rarefaction`
4. `PDEBase.Hyperbolic.riemannShock` (in `lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — blocks:
   - `PDEBase.Hyperbolic.riemann_problem_shock`
5. `PDEBase.Hyperbolic.fluxDerivInv` (in `lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — blocks:
   - `PDEBase.Hyperbolic.fluxDerivInv_spec`
6. `PDEBase.Hyperbolic.riemannRarefaction` (in `lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — blocks:
   - `PDEBase.Hyperbolic.riemann_problem_rarefaction`

To enable challenges for these two modules, those six definitions would need to be moved into `Spec/` (e.g. `PDEBase.Spec.Hyperbolic.*`).

## Results left out / unlisted headline results / build verification

- **Results left out from notes:** None. All ten proposed declarations exist in the two modules and received notes.
- **Results left out from challenges:** All four theorems (`isIntegralSolution_piecewiseConst_iff`, `fluxDerivInv_spec`, `riemann_problem_shock`, `riemann_problem_rarefaction`), for the blocking-definition reason above.
- **Unlisted headline results:** None. Neither module declares any other public theorems or definitions.
- **Challenge modules built:** None (no challenge modules were created).

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the definitions or theorems are vacuous:
  - `IsIntegralSolution` requires `MemLp ... ⊤` and explicitly asserts `IntegrableOn` and `Integrable` for both integrals before equating their sum to zero, and evaluates `deriv` of `v` only on `{p | 0 < p.2}` where `{p | 0 ≤ p.2}` is a neighborhood so `ContDiffOn ℝ 1` yields genuine classical partial derivatives.
  - `SatisfiesEntropyCondition` divides by `t` only under `0 < t`.
  - `riemannShock`, `fluxDerivInv`, and `riemannRarefaction` are total functions whose divisions (`x / t`, `(F u_l - F u_r) / (u_l - u_r)`), `deriv F`, and `Function.invFun (deriv F)` are only evaluated under `t > 0`, `u_r < u_l` (or `u_l < u_r`), and `ContDiff ℝ 2 F` with `F'' ≥ θ > 0` in the theorems that use them.
- **Fidelity differences from Evans (2010), §3.4.1–§3.4.4 (pp. 135–155):**
  - **Uniqueness omitted** in `riemann_problem_shock` and `riemann_problem_rarefaction` (Evans's Theorem 4 (i) and (ii) cite §3.4.3 Theorem 3 for uniqueness, which is not yet formalized in the library).
  - `IsIntegralSolution` tests against $C^1$ compactly supported functions on $\mathbb{R} \times [0, \infty)$ rather than $C_c^\infty$.
  - `fluxDerivInv_spec`, `riemann_problem_shock`, and `riemann_problem_rarefaction` assume $F \in C^2(\mathbb{R})$ rather than $F \in C^\infty(\mathbb{R})$.
  - `isIntegralSolution_piecewiseConst_iff` covers piecewise-constant states with a straight shock line $x = x_0 + \sigma t$ rather than general piecewise-$C^1$ solutions along a curved shock.
- **Uncertainties:** None.
