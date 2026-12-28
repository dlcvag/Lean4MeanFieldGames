# Fidelity audit: Vanishing-Viscosity-Cauchy-Existence

Rechecked on 12 December 2026; the statement is unchanged. (Updated fingerprint `2e236fc81a762b98e36327ecf8e466949703317ad45bc36042dfdefe71313d1b`; `git diff a0791a22 HEAD` confirms that only the missing wikilink `[[Bounded-Hamiltonian]]` was added to line 15 of `vault/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.md`, leaving the mathematical statement, challenge, and Lean declarations unchanged.)

- **Note:** `Vanishing-Viscosity-Cauchy-Existence` (`vault/PDEBase/HamiltonJacobi/Vanishing-Viscosity-Cauchy-Existence.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.vanishing_viscosity_cauchy`, `PDEBase.HamiltonJacobi.tran_theorem_1_13_unconditional`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingViscosityCauchy` (`Challenges/PDEBase/HamiltonJacobi/VanishingViscosityCauchy.lean`)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 1.13 (`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`, lines 659–675, proof lines 677–700), with viscous-solution existence, uniqueness, and uniform gradient/time-derivative bounds discharged by Theorem 1.25 (`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex`, lines 1280–1304).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `62cb0a78266a50c56a5bb080919a5c04d836cc44a42afca3374fa4a77403bf52`

## Reconstructed premises from source

Theorem 1.13 of Tran (2021) considers the viscous Cauchy problem
`u_t^\varepsilon + H(Du^\varepsilon) = \varepsilon \Delta u^\varepsilon` on `\mathbb{R}^n \times (0, \infty)` with initial datum `u^\varepsilon(x, 0) = u_0(x)` on `\mathbb{R}^n`, assuming `u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)`, continuous `H = H(p)`, existence of a unique smooth solution `u^\varepsilon` for every `\varepsilon > 0`, and an `\varepsilon`-independent a priori estimate `\lvert u_t^\varepsilon \rvert + \lvert Du^\varepsilon \rvert \le C` on `\mathbb{R}^n \times [0, \infty)` for `\varepsilon \in (0, 1)`. It concludes that a subsequence `\{\varepsilon_j\} \searrow 0` satisfies `u^{\varepsilon_j} \to u` locally uniformly on `\mathbb{R}^n \times [0, \infty)` for some `u \in C(\mathbb{R}^n \times [0, \infty))` which is a viscosity solution of `u_t + H(Du) = 0` with `u(x, 0) = u_0(x)`.

Per the owner's decisions in `docs/TRAN2021_PLAN.md` (29 November 2026, section 14: viscous solutions are constructed rather than assumed; 30 November 2026, section 14, alternative 3: `H \in C^3` with bounded derivatives up to order 3 replaces `C^2`; 7 December 2026, section 16: `v0.1` includes Theorem 1.13 with nothing assumed about the viscous solutions, with `\varepsilon n < 1` per row 29 of `paper_registry/misprints/Tran2021.md`), this note formalizes the unconditional version obtained by supplying the viscous solutions and Bernstein bound from Theorem 1.25. When `H(x, p) = H_s(p)` is independent of `x`, `H_s \in C^3(\mathbb{R}^n)` automatically implies `IsBoundedHamiltonian 3 (fun _ p => H_s p)` by compactness of closed balls, and Theorem 1.25's coercivity `\Phi(x, p) = \frac{1}{2} H_s(p)^2 \to +\infty` reduces to `\lvert H_s(p) \rvert \to \infty` as `\lVert p \rVert \to \infty`. The book's conditional form (with continuous `H` and no coercivity) remains separately in `Vanishing-Viscosity-Limit`.

## Binder and hypothesis audit

Covers both `vanishing_viscosity_cauchy` (first form) and `tran_theorem_1_13_unconditional` (second form, where `E`, `hE`, `hE0` are existential conclusions rather than hypotheses), including every field of the project-defined structure `InitialDatum`.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension for `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(hn : 0 < n)` | standing | Positive dimension `n \ge 1` implicit in `\mathbb{R}^n` and required for `\varepsilon_k n < 1` and `\varepsilon_k = 1 / (n (k + 2))`. |
| `{Hs : Eucl n → ℝ}` | source | Autonomous Hamiltonian `H(p)` in Tran Theorem 1.13 (`H(x, p) = H_s(p)`). |
| `(hHs : ContDiff ℝ 3 Hs)` | ruled (docs/TRAN2021_PLAN.md, section 14, 30 November 2026, and section 16, 7 December 2026) | `C^3` smoothness of `H_s`, supplying `IsBoundedHamiltonian 3 (fun _ p => H_s p)` for Theorem 1.25 without assuming viscous solutions. |
| `(hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ \lvert Hs p \rvert)` | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | Equivalent to `IsCoercivePhi (fun _ p => H_s p)` since `D_x H = 0`, required to discharge viscous-solution bounds via Theorem 1.25; conditional Theorem 1.13 without coercivity is in `Vanishing-Viscosity-Limit`. |
| `{u₀ : Eucl n → ℝ}` | source | Initial datum `u_0` of the Cauchy problem. |
| `{A0 A1 A2 : ℝ}` | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | Quantitative uniform bounds on `u_0`, `Du_0`, `D^2 u_0` for Theorem 1.25. |
| `hu₀.contDiff : ContDiff ℝ 2 u₀` (`InitialDatum`) | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | `u_0 \in C^2(\mathbb{R}^n)` hypothesis of Theorem 1.25 (replacing `BUC \cap Lip` of conditional Theorem 1.13). |
| `hu₀.bound0 : ∀ y, ‖u₀ y‖ ≤ A0` (`InitialDatum`) | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | Uniform bound on `u_0` (forces `0 \le A_0` since `Eucl n` is nonempty). |
| `hu₀.bound1 : ∀ y, ‖fderiv ℝ u₀ y‖ ≤ A1` (`InitialDatum`) | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | Uniform bound on `Du_0`; genuine Fréchet derivative by `hu₀.contDiff`. |
| `hu₀.bound2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ A2` (`InitialDatum`) | ruled (docs/TRAN2021_PLAN.md, section 14, 29 November 2026, and section 16, 7 December 2026) | Uniform bound on `D^2 u_0`; genuine second Fréchet derivative by `hu₀.contDiff`. |
| `{E : ℕ → ℝ}` (`vanishing_viscosity_cauchy` only) | source | Sequence of viscosities `\varepsilon_k` for the vanishing viscosity limit (existentially quantified in `tran_theorem_1_13_unconditional`). |
| `(hE : ∀ k, 0 < E k ∧ E k * n < 1)` (`vanishing_viscosity_cauchy` only) | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026; paper_registry/misprints/Tran2021.md, row 29) | Positive viscosities in `(0, 1/n)` as required by Theorem 1.25 (owner's decision of 7 December 2026); does not restrict the `\varepsilon \to 0` limit. |
| `(hE0 : Tendsto E atTop (𝓝 0))` (`vanishing_viscosity_cauchy` only) | source | Vanishing viscosity condition `\varepsilon_k \to 0`. |

## Conclusion, definitions, and vacuity check

1. **Viscous solutions and uniqueness (`vanishing_viscosity_cauchy` and `tran_theorem_1_13_unconditional`).**
   - For each `k`, `U k` satisfies `IsGlobalHJSolution (E k) 0 (fun _ p => Hs p) u₀ (U k)` (giving `U k (x, 0) = u₀ x` and closed classical solutions on every `\mathbb{R}^n \times [0, T]` with `\lambda = 0`, solving `u_t - \varepsilon_k \Delta u + H_s(\nabla u) = 0`) and `IsViscousHJSolutionL (E k) 0 (fun _ p => Hs p) T (U k)` for every `T > 0`.
   - Uniqueness holds among all `v` that belong to `IsViscousHJSolutionL (E k) 0 (fun _ p => Hs p) T` for all `T > 0` with `v (x, 0) = u₀ x`, giving `v (x, t) = U k (x, t)` for all `x` and `t \ge 0`.
   - The uniform derivative bound `\lvert deriv (fun s => U k (x, s)) t \rvert + ‖gradient (fun y => U k (y, t)) x‖ ≤ C` holds for all `k`, `x`, and `t > 0`. Because `IsGlobalHJSolution` provides `IsHeatRegular (t + 1) (U k)`, `U k (x, ·)` is `C^1` on `Ioc 0 (t + 1)` (containing the open neighborhood `Ioo 0 (t + 1)` of `t`) and `U k (·, t)` is `C^2` on `\mathbb{R}^n`, so both `deriv` and `gradient` are genuine derivatives rather than junk values. Although `0 \le C` is not written explicitly, `0 \le C` follows immediately from the nonnegative left-hand side at any `t > 0`. Restricting the bound to `t > 0` (versus `t \ge 0` in the book) is documented in the note's Fidelity section.

2. **Subsequence, coordinate convention, and viscosity limit.**
   - `σ : ℕ → ℕ` is `StrictMono` with `E (σ j) → 0`.
   - `u : ℝ × Eucl n → ℝ` (ordered `(t, x)`) is `ContinuousOn` on `Ici 0 ×ˢ univ`, satisfies `u (0, x) = u₀ x`, and is the locally uniform limit on `Ici 0 ×ˢ univ` of `fun j z => U (σ j) (z.2, z.1)`. Here `z = (t, x)` so `z.2 = x`, `z.1 = t`, properly reconciling the `(x, t)` convention of `IsGlobalHJSolution` with the `(t, x)` convention of `IsViscositySolution`. In Mathlib, `TendstoLocallyUniformlyOn` uses neighborhoods in `𝓝[s] x`, matching uniform convergence on compact subsets of `[0, \infty) \times \mathbb{R}^n`.
   - `IsViscositySolution (Ioi 0) (fun _ _ p => Hs (rieszSymm n p)) u` tests on the open time set `(0, \infty)` (where relative extrema agree with ambient local extrema), evaluates `fderiv ℝ φ (t₀, x₀) (1, 0)` for `\partial_t \varphi` and `rieszSymm n ((fderiv ℝ φ (t₀, x₀)).comp inr)` for `\nabla_x \varphi`, matching `gradient` in the viscous equation and Evans/Tran's definition of viscosity solution of `u_t + H_s(Du) = 0`.

3. **Prose vs Lean and vacuity.**
   - Both the first form (`vanishing_viscosity_cauchy`) and the second form (`tran_theorem_1_13_unconditional`) in `## Statement` match the Lean signatures clause for clause.
   - All differences from Tran's conditional Theorem 1.13 are transparently documented in `## Fidelity` with exact references to `docs/TRAN2021_PLAN.md` and `paper_registry/misprints/Tran2021.md` (row 29).
   - Non-vacuity holds via `n = 1`, `H_s(p) = \lVert p \rVert^2`, `u_0 = 0`, `A_0 = A_1 = A_2 = 0`, `E_k = 1 / (k + 2)`. No integral, supremum/infimum, or division junk value appears.

4. **Coherence note.**
   - Adding `[[Bounded-Hamiltonian]]` to `## Statement` (and the `.mk` constructors to their definition notes) cleared all earlier warnings; `mfg.py coherence` now reports `1160 notes, 0 problems`, and there is no zero-argument `Prop` in its closure.

Verdict: PASS
