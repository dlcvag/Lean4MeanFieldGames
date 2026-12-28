# Report: FRIEDMAN-DIRICHLET-HAHN-BANACH

## Summary

Source: A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), Section 4.9, Definition 4.9.1 and Theorems 4.9.3–4.9.4 (printed pp. 156–158; PDF pp. 82–83).

### Stated and proved

In `lean/PDEBase/Elliptic/GreenFunction.lean` (namespace `PDEBase.Elliptic`), matching the signatures in `docs/proposals/FRIEDMAN-DIRICHLET-HAHN-BANACH.md`:

- `laplaceFundamentalKernel`: unnormalized fundamental solution $k(x, y)$ of the Laplace equation on $\mathbb{R}^n$ (`-Real.log ‖x - y‖` for $n = 2$, `‖x - y‖ ^ (2 - (n : ℝ))` otherwise; p. 156).
- `IsLaplaceGreenFunction`: Definition 4.9.1 (p. 157) — decomposition $G(x, y) = k(x, y) + h(x)$ on $\overline{U} \setminus \{y\}$ with $h$ harmonic on $U$, continuity of $x \mapsto G(x, y)$ on $\overline{U} \setminus \{y\}$, and $G(x, y) = 0$ on $\partial U$.
- `HasExteriorReflectionCondition`: Friedman's exterior reflection condition (P) on $\partial U \subseteq \mathbb{R}^2$ (p. 157).
- `exists_greenFunction_planar`: Theorem 4.9.4 (pp. 157–158) — existence of a Green's function for the Laplacian on any nonempty bounded open set $U \subseteq \mathbb{R}^2$ satisfying `HasExteriorReflectionCondition U`. The proof follows Friedman's Hahn–Banach construction on $C(\partial U, \mathbb{R})$ using `PDEBase.Elliptic.harmonic_weak_maximum_principle`, `PDEBase.Elliptic.harmonic_dirichlet_uniqueness`, Mathlib's `exists_extension_norm_eq`, explicit first and second Fréchet derivatives of $z \mapsto (x \mapsto \log \|z - x\|)$ in $C(\partial U, \mathbb{R})$, and exterior boundary approximation via condition (P).

### What Mathlib and the library already had

- `PDEBase.Elliptic.harmonic_weak_maximum_principle` (Theorem 4.9.2) and `PDEBase.Elliptic.harmonic_dirichlet_uniqueness` (Theorem 4.9.1) in `lean/PDEBase/Elliptic/HarmonicMaximum.lean`.
- `InnerProductSpace.HarmonicOnNhd`, `exists_extension_norm_eq` (Hahn–Banach), and the sup-norm Banach space `C(K, ℝ)` in Mathlib.
- `PDEBase.Interface.Potential` re-exports TauCeti's Newtonian kernels and Poisson integrals for half-spaces and the unit ball, but neither Mathlib nor `PDEBase` had Green's functions on general domains or Dirichlet-problem existence on general $C^2$ domains.

### What is left out and why

- **Theorem 4.9.3 (p. 156, existence of a classical solution to the Dirichlet problem on a bounded $C^2$ domain):** Left out, and `lean/PDEBase/Elliptic/DirichletHahnBanach.lean` was not created (per task rules).
  - *Difference from task summary:* In Section 4.9, Friedman does **not** prove Theorem 4.9.3 by Hahn–Banach; he quotes it without proof on p. 156 and explicitly defers its proof to Section 5.4 (via double-layer potentials and Fredholm theory).
  - Neither Mathlib nor `PDEBase` has $C^2$ boundary parametrizations, surface measures/double-layer potentials on general $C^2$ domains, or Perron's method. Adding Theorem 4.9.3's conclusion as a hypothesis would be empty.
- **Geometric derivation of Condition (P) from $\partial\Omega \in C^1$ (p. 157):** Friedman explicitly omits the proof that a $C^1$ boundary satisfies condition (P) ("the proof is omitted"). Accordingly, `exists_greenFunction_planar` takes `HasExteriorReflectionCondition U` as a named hypothesis.

### Minor source remarks

- On p. 156, the higher-dimensional branch of $k(x, y)$ is printed as "$n > 3$" (meaning $n \ge 3$).
- On p. 157–158, Friedman writes $\max_{x \in \partial\Omega} |z - x| / |z' - x| \to 1$ in condition (P) and $\|f_z - f_{z'}\| = \max_{x \in \partial\Omega} \log(|z - x| / |z' - x|) \to 0$ on p. 158 (omitting the absolute value around $\log$). Uniform convergence of $|\log(\|z - x\| / \|z' - x\|)| \to 0$ requires two-sided uniform convergence $\sup_{x \in \partial\Omega} |\|z - x\| / \|r(z) - x\| - 1| \to 0$, which is what `HasExteriorReflectionCondition` states.

### New definitions needing owner approval

All in `lean/PDEBase/Elliptic/GreenFunction.lean` (namespace `PDEBase.Elliptic`):
1. `laplaceFundamentalKernel`
2. `IsLaplaceGreenFunction`
3. `HasExteriorReflectionCondition`

### Verification

- `lake build PDEBase.Elliptic.GreenFunction check_axioms`: succeeded (0 errors, 0 warnings other than the standard `import Mathlib` module notice).
- `lake exe check_axioms PDEBase.Elliptic.GreenFunction`: `check_axioms: OK (133 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11313 declarations in 470 modules)`, `check_axioms: OK (10474 declarations)`, `coherence: 482 notes, 0 problems`; unrelated pre-existing LaTeX error in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` on `∞`).
