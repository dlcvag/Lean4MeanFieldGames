# Report: `CONTROL-EULER-LAGRANGE-CONTRACT`

## Notes and challenges written

- **Vault notes:**
  - `vault/PDEBase/Control/Euler-Lagrange-Equations.md` (`PDEBase.Control.euler_lagrange_equations`)
  - `vault/PDEBase/Control/Hamiltons-ODE.md` (`PDEBase.Control.hamiltons_ode`)
- **Challenge module and config:**
  - `Challenges/PDEBase/Control/EulerLagrange.lean`
  - `Challenges/PDEBase/Control/EulerLagrange.json`

## Coverage and unmatched items

- **Results left out:** None. Both note names in `packet.toml` match the two public theorems in `lean/PDEBase/Control/EulerLagrange.lean`.
- **Headline results without a note name:** None. All other declarations in `lean/PDEBase/Control/EulerLagrange.lean` are `private` helpers, and the module introduces no new definitions or `structure`s.
- **Definitions blocking a challenge:** None. Both theorem signatures use only Mathlib declarations (`EuclideanSpace`, `Fin`, `ContDiff`, `ContDiffOn`, `Set.Icc`, `Set.Ioo`, `derivWithin`, `deriv`, `gradient`, `DifferentiableAt`, `HasDerivAt`, `inner`, `intervalIntegral`).

## Checks performed

- Built `lake build Challenges.PDEBase.Control.EulerLagrange`: succeeded (exit code 0; only the expected `sorry` warnings on the two challenge theorems and the Mathlib module-system import notice).
- Ran read-only Python validation with `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`):
  - Both notes load cleanly; `evansPartialDifferentialEquations2010` is present in `bibliography/mfgv10_nn.bib`.
  - `Challenges.PDEBase.Control.EulerLagrange` loads cleanly with both theorem names.
  - `book.check_statement` returned zero errors for both notes, and `book.fragment` generated valid LaTeX theorem environments for both.

## Vacuity, fidelity, and open questions

- **Vacuity:** Neither statement is vacuous.
  - Both hypotheses are satisfiable (e.g. $L(v, q) = \tfrac{1}{2}\Vert v\Vert^2$, $\mathbf{v}(p_0, q_0) = p_0$, $H(p_0, q_0) = \tfrac{1}{2}\Vert p_0\Vert^2$, $t = 1$, $x \equiv 0$, $p \equiv 0$).
  - In `euler_lagrange_equations`, `ht : 0 < t` and `ContDiffOn ℝ 2 w (Set.Icc 0 t)` guarantee that `derivWithin w (Set.Icc 0 t)` is a genuine continuous derivative on $[0, t]$, so both action integrands are continuous on $[0, t]$ and interval-integrable (never default 0 integrals). `ContDiff ℝ 2 L` ensures both partial gradients are genuine everywhere, `Set.Icc 0 t ∈ 𝓝 s` on `(0, t)` ensures `deriv x s` is genuine, and `DifferentiableAt` of the momentum map is explicitly concluded.
  - In `hamiltons_ode`, `ContDiff ℝ 2 L` and `ContDiffOn ℝ 2 x (Set.Icc 0 t)` ensure all derivatives and partial gradients in the hypotheses are genuine on `(0, t)`, and the conclusion explicitly certifies `DifferentiableAt` for `p` and both partial maps of `H` along with `HasDerivAt (fun r => H (p r, x r)) 0 s`.
- **Differences from source** (Evans 2010, §3.3.1, Theorems 1–2, pp. 116 and 119):
  - Regularity is relaxed from $C^\infty$ to $L \in C^2$ (and $\mathbf{v} \in C^1$ in Theorem 2), which is strictly more general.
  - Both theorems state their ODE conclusions (and constancy of $H(p(s), x(s))$ in Theorem 2) on the open interval `(0, t)` rather than `[0, t]`, because Mathlib's `deriv` is two-sided and `p` is only constrained on `(0, t)`.
  - Dimension `n : ℕ` allows $n = 0$ (trivial case), whereas Evans works implicitly in $\mathbb{R}^n$ with $n \ge 1$.
- **Uncertainties:** None.
