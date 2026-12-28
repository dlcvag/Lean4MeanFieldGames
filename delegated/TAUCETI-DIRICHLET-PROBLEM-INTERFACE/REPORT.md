# Report: TAUCETI-DIRICHLET-PROBLEM-INTERFACE

## Summary of results and verdicts

| Evans §6.2 result | Interface declaration (`PDEBase.Elliptic.*`) | Upstream (`TauCeti.PDE.*`) | Verdict |
|---|---|---|---|
| Theorem 2(i) (p. 318), upper energy estimate | `norm_energyFormH1_le` | `UniformlyEllipticOn.norm_energyFormH1_le` | **more general** (all of $H^1(\Omega)$ on arbitrary open $\Omega$, explicit constant $\Lambda + \beta + \gamma$; uses pointwise bounds on $\Omega$ rather than a.e. $L^\infty$ bounds) |
| Theorem 2(ii) (p. 318), Gårding inequality | `garding_energyFormH1_self_norm_of_norm_le` | `UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le` | **more general** (all of $H^1(\Omega)$ on arbitrary open $\Omega$, no sign condition on $c$, explicit constants; uses pointwise bounds on $\Omega$ rather than a.e. $L^\infty$ bounds) |
| Theorem 3 (p. 319), first existence theorem (coercive) | `existsUnique_isWeakSolutionDirichlet` | `existsUnique_isWeakSolutionDirichlet` | **narrower** (assumes coercive form on $H_0^1(\Omega)$ rather than shifting a general operator by $\mu \ge \gamma$; $\Omega$ need not be bounded) |
| Theorem 3 (p. 319), first existence theorem (mass floor) | `existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound` | `UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound` | **more general** on domain ($\Omega$ need not be bounded); states mass floor $c \ge \delta$ with $\beta^2 < 4\lambda\delta$ directly rather than shifting $c$ by $\mu \ge \gamma$ |
| Theorem 4(i) (p. 321), Fredholm alternative dichotomy | `fredholmAlternative_isWeakSolutionDirichlet_sub_const` | `fredholmAlternative_isWeakSolutionDirichlet_sub_const` | **narrower** (scalar mass shift $c - \kappa$ of a coercive base form on bounded $\Omega$; omits formal adjoint $L^*$, $\dim N = \dim N^*$, and orthogonality criterion) |
| Theorem 4(ii) (p. 321, partial), finite-dimensional kernel | `finiteDimensional_ker_one_sub_smul_dirichletMassOperator` | `finiteDimensional_ker_one_sub_smul_dirichletMassOperator` | **narrower** (finite dimensionality of kernel only; omits adjoint $L^*$ and range characterization) |
| Theorem 6 (p. 324), boundedness of the inverse | `norm_le_of_isWeakSolutionDirichlet` | `norm_le_of_isWeakSolutionDirichlet` | **narrower** (requires explicit coercivity lower bound $C \|w\|^2 \le B[w, w]$ rather than merely $\ker L = \{0\}$ on a bounded domain) |

## TauCeti modules imported

- `TauCeti.Analysis.PDE.EnergyForm.Sobolev`
- `TauCeti.Analysis.PDE.DirichletProblem`
- `TauCeti.Analysis.PDE.FredholmAlternative`

## New definitions (`abbrev`s requiring owner approval)

- `PDEBase.Elliptic.UniformlyEllipticOn`
- `PDEBase.Elliptic.energyIntegrand`
- `PDEBase.Elliptic.energyFormH1`
- `PDEBase.Elliptic.energyFormH1L0`
- `PDEBase.Elliptic.IsWeakSolutionDirichlet`
- `PDEBase.Elliptic.dirichletMassOperator`

## Readability and gaps

- **Readability:** The restated theorems are phrased over TauCeti's Sobolev types `TauCeti.W1p mu Omega 2` and `TauCeti.W1p0 mu Omega 2` and the six `abbrev`s above; a reader must unfold those upstream definitions to see the explicit integral and norm formulas.
- **What is narrower or missing vs. Evans §6.2:**
  - Theorem 4(ii) (p. 321): TauCeti does not formalize the formal adjoint operator $L^*$, the equality $\dim N = \dim N^*$, or the solvability condition $f \perp N^*$.
  - Theorem 6 (p. 324): TauCeti proves $\|u\|_{H^1} \le \|f\|_{L^2}/C$ under coercivity, not for general non-coercive injective operators on bounded domains.

## Checks run

- `lake build PDEBase.Interface.DirichletProblem check_axioms`: passed.
- `lake exe check_axioms PDEBase.Interface.DirichletProblem`: `check_axioms: OK (28 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK`, `check_axioms: OK`, `coherence: 456 notes, 0 problems`).

## Uncertainties

- None.
