# Plan for Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`TRAN2021-PLAN`)

**Date:** 23 November 2026. **Status:** a plan. No Lean has been written or compiled, and every Lean block below is a draft that has **not been compiled**. The inventory is [inventories/Tran2021.md](inventories/Tran2021.md), the conventions for a book's package are in [BOOK_PACKAGES.md](BOOK_PACKAGES.md), and the record is `paper_registry/Tran2021.toml`.

The book has eight chapters and eight appendices, with 299 numbered items and 66 exercises. This plan gives the order of the chapters, the first chapter's definitions and first batch in detail, the settings, what each chapter needs from the library, and the questions to settle before any Lean is written. Proofs follow the book's own, step by step, and a deviation is asked about first.

## 1. Order of the chapters

| Order | Chapter | Items | Why here |
|---|---|---|---|
| 1 | **1. Viscosity solutions** | 48 | Everything else uses its definitions, the comparison principle and Perron's method. Its first four sections need nothing the library lacks |
| 2 | **Appendix F. Sup-convolutions** | 4 | Short, self-contained, uses only Chapter 1's differentials, and is a standard tool for the later chapters |
| 3 | **2. Convex Hamiltonians** | 54 | The library already has the Legendre transform, the Hopf–Lax formula, dynamic programming and Tonelli existence in a nearby setting, so this chapter tests most directly whether the library serves a book. Sections 2.6 and 2.7 (a.e. subsolutions, maximal subsolutions) are used by Chapters 4, 6 and 7 |
| 4 | **4. Periodic homogenization**, sections 4.1 to 4.5 | about 25 | The cell problem and the effective Hamiltonian, on which Chapters 6, 7 and 8 rest. Needs Chapters 1 and 2 only |
| 5 | **Appendix D. Minimizers of the action** | 6 | Needed by Chapters 6 and 7. The library has the whole-space case |
| 6 | **6. Convex equations in a torus** | 28 | Vanishing discount and backward characteristics. Needs Sion's theorem, which Mathlib and the library have, and measures on a compact space |
| 7 | **7. Weak KAM theory** | 47 | Needs Chapter 6, an Euler–Lagrange flow, and for its PDE half the viscous cell problem |
| 8 | **4. Periodic homogenization**, sections 4.6 to 4.8 | about 19 | Nonconvex formulas, rates and examples: long, and nothing later needs them |
| 9 | **5. Almost periodic homogenization** | 21 | Needs almost periodic functions, which nothing here has. Independent of Chapters 6 to 8 |
| 10 | **3. Nonconvex Hamiltonians** | 19 | Differential games need non-anticipating strategies and controlled ODEs with measurable controls. The Hopf formula and the monotone schemes could come earlier, apart from the rest |
| 11 | **8. Further properties of the effective Hamiltonian** | 8 | Rests on Chapters 4, 6 and 7 |
| Last | **Appendices C, E, G** | 17 | C is independent convex geometry. E states two theorems without proof. G is a sketch |

Appendix B (Sion's theorem) needs no work: Mathlib has `Sion.exists_isSaddlePointOn` and the library has `AnalysisBase.Convex.sion_minimax`. Appendix A is notation, and Appendix H is solutions to exercises.

**What the vanishing-viscosity results need.** Theorems 1.13, 1.25, 1.42, 1.46 and 1.47 and Lemmas 1.44 and 1.48 are about smooth solutions of the viscous equations. The book takes their existence from the literature and, for the adjoint method, a fundamental solution with three listed properties. They can be stated as the book states them, with existence as a hypothesis, and proved from there. Removing the hypothesis is parabolic and elliptic theory on the whole space that the library does not have. So they form the last batch of Chapter 1, and their unconditional versions are not part of this plan.

## 2. Settings (section 14 of `plan.md`)

Section 14 asks for explicit Euclidean, periodic or cylinder settings for calculus and PDE. The book works in three:

| The book's setting | Proposed formal setting | Notes |
|---|---|---|
| The whole space `ℝⁿ` (Chapters 1 to 3, 5) | `EuclideanSpace ℝ (Fin n)` | The book's `\|p\|` and `p · q` are the Euclidean norm and inner product, and Lemma 1.33 and others state sharp constants, so the sup norm of `Fin n → ℝ` would not be faithful |
| The flat torus `𝕋ⁿ = ℝⁿ/ℤⁿ` (Chapters 4, 6, 7, 8, Appendices D, G) | `ℤⁿ`-periodic functions on `EuclideanSpace ℝ (Fin n)`: the library's hybrid model (`plan.md`, section 14, "Torus trial"), with `AnalysisBase.Domains.IsPeriodic` (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`) | A viscosity solution on the torus is then a periodic viscosity solution on `ℝⁿ`, so Chapter 1 applies with no transfer. Measures on `𝕋ⁿ × ℝⁿ` (Chapters 6 and 7) do need the quotient, `UnitAddTorus (Fin n)` |
| A bounded open set `U` with its boundary (Appendix E, some exercises) | An open set `U : Set (EuclideanSpace ℝ (Fin n))` and its closure | Only Appendix E states results here |
| Space-time `ℝⁿ × (0,∞)` or `ℝⁿ × (0,T)` | `ℝ × EuclideanSpace ℝ (Fin n)`, time first | The library's order, as in `PDEBase.HamiltonJacobi.IsViscositySubsolution` and the cylinder Sobolev spaces. The book writes `(x,t)`. A stated divergence. See question Q3 |

**Viscosity solutions are the central definition.** What exists:

- **Mathlib:** nothing. Searches for "viscosity" and "Hamilton–Jacobi" find no file.
- **TauCeti:** `IsMongeAmpereViscositySubsolution` and its companions (`TauCeti/Analysis/Convex/MongeAmpere/Viscosity.lean:89`), which are for the Monge–Ampère equation and second order. Not usable here.
- **This library:** `PDEBase.HamiltonJacobi.IsViscositySubsolution`, `IsViscositySupersolution` and `IsViscositySolution` (`lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:80, 97, 114`), following Evans, for `∂ₜu + H(t,x,Dₓu) = 0` on `I × ℝᵈ`. Test functions are globally `C¹`, extrema are local and not strict, the gradient is a continuous linear functional, and neither the initial condition nor continuity is part of the predicate. The same file proves the equivalence with smooth test functions, touching by `C¹` functions at a point of differentiability, and consistency.

The book needs more than that one definition:

1. **Static equations** `F(x, u, Du) = 0` on an open set (Definition 1.9), which the library does not have. Most of the book is about these: `u + H(x,Du) = 0`, the cell problem, the metric problem.
2. **The definition by sub- and superdifferentials** (Definitions 1.7 and 1.9), and its equivalence with test functions (Theorem 1.8).
3. **The Cauchy problem with its initial condition and its class** (Definition 1.5), and the terminal value problem with reversed inequalities (Definition 3.1).
4. Later, **boundary conditions in the viscosity sense** (Definition E.1), and **discontinuous solutions by envelopes**, which Theorem 1.34 uses and the book does not define as a numbered item.

Proposed: the book's challenge states the book's own definitions (section 3), as a paper's does. The general notions among them, the differentials and the static definition, also go into the library, in `PDEBase/HamiltonJacobi/` and `AnalysisBase`, with the comparison principle and Perron's method, since they are not the book's own. The book's solution modules then prove that its definitions agree with the library's, and cite the library for what it already proves (Lemma 1.15 and Theorem 1.16).

## 3. Chapter 1: definitions

All of this is draft Lean, **not compiled**, written to show the shape of the statements and the choices in them. `𝔼 n` abbreviates `EuclideanSpace ℝ (Fin n)` and would be `local notation`.

**Sub- and superdifferentials (Definition 1.7).** The book defines them by a limit superior and a limit inferior of a difference quotient. In Lean the `limsup` of a real function that is not bounded above is a junk value, so the definition is stated with an explicit `ε`, which says the same thing and cannot be satisfied vacuously.

```lean
-- NOT COMPILED. Draft.
/-- The Fréchet superdifferential `D⁺u(x)`. -/
def superdifferential {n : ℕ} (u : 𝔼 n → ℝ) (x : 𝔼 n) : Set (𝔼 n) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, u y - u x - inner ℝ p (y - x) ≤ ε * ‖y - x‖}

/-- The Fréchet subdifferential `D⁻u(x)`. -/
def subdifferential {n : ℕ} (u : 𝔼 n → ℝ) (x : 𝔼 n) : Set (𝔼 n) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, -(ε * ‖y - x‖) ≤ u y - u x - inner ℝ p (y - x)}
```

The book defines them for a function on an open set `Ω` at a point of `Ω`. A neighbourhood filter at a point of an open set sees only the set, so the definitions above take a function on the whole space and need no `Ω`. The library's `AnalysisBase.Convex.IsSupergradient` is the same condition written with an increment `h`.

**Static equations (Definition 1.9).** `F : 𝔼 n → ℝ → 𝔼 n → ℝ` is the book's `F(x, z, p)`.

```lean
-- NOT COMPILED. Draft.
structure IsViscositySubsolution {n : ℕ} (Ω : Set (𝔼 n)) (F : 𝔼 n → ℝ → 𝔼 n → ℝ)
    (u : 𝔼 n → ℝ) : Prop where
  continuousOn : ContinuousOn u Ω
  le_zero : ∀ x ∈ Ω, ∀ p ∈ superdifferential u x, F x (u x) p ≤ 0

structure IsViscositySupersolution {n : ℕ} (Ω : Set (𝔼 n)) (F : 𝔼 n → ℝ → 𝔼 n → ℝ)
    (u : 𝔼 n → ℝ) : Prop where
  continuousOn : ContinuousOn u Ω
  zero_le : ∀ x ∈ Ω, ∀ p ∈ subdifferential u x, 0 ≤ F x (u x) p

def IsViscositySolution {n : ℕ} (Ω : Set (𝔼 n)) (F : 𝔼 n → ℝ → 𝔼 n → ℝ) (u : 𝔼 n → ℝ) : Prop :=
  IsViscositySubsolution Ω F u ∧ IsViscositySupersolution Ω F u
```

The book's definition is of "a function `u ∈ C(Ω)`", so continuity is a field. `Ω` open and `F` continuous are the book's standing assumptions and stay hypotheses of the theorems. See question Q4.

**The Cauchy problem (Definition 1.5).** The book states it for `uₜ + H(Du) = 0` and uses it from Section 1.4 on for `uₜ + H(x,Du) = 0`. The draft takes `H(x,p)`, which contains the first.

```lean
-- NOT COMPILED. Draft. Time first: a point of space-time is `(t, x)`.
structure IsViscositySubsolutionCauchy {n : ℕ} (H : 𝔼 n → 𝔼 n → ℝ) (u₀ : 𝔼 n → ℝ)
    (u : ℝ × 𝔼 n → ℝ) : Prop where
  /-- Bounded and uniformly continuous on `[0,T) × ℝⁿ`, for each `T > 0`. -/
  bounded : ∀ T > 0, ∃ C, ∀ t ∈ Set.Ico 0 T, ∀ x, |u (t, x)| ≤ C
  uniformContinuousOn : ∀ T > 0, UniformContinuousOn u (Set.Ico 0 T ×ˢ Set.univ)
  /-- The test, at a strict local maximum of `u - φ` in `(0,∞) × ℝⁿ`. -/
  test : ∀ φ : ℝ × 𝔼 n → ℝ, ContDiffOn ℝ 1 φ (Set.Ioi 0 ×ˢ Set.univ) →
    ∀ t₀ > 0, ∀ x₀ : 𝔼 n,
      (∀ᶠ z in 𝓝[≠] (t₀, x₀), u z - φ z < u (t₀, x₀) - φ (t₀, x₀)) →
        fderiv ℝ φ (t₀, x₀) (1, 0) + H x₀ (gradient (fun x => φ (t₀, x)) x₀) ≤ 0
  initial_le : ∀ x, u (0, x) ≤ u₀ x
```

The supersolution has a strict local minimum, the reversed inequality and `u₀ x ≤ u (0, x)`. Four choices are made here and each is a question below: the test function's gradient where the book prints the solution's (finding `TRAN-DEF-TEST-GRADIENT`); a strict *local* maximum where the book says "strict max" (Q5); no normalization `u = φ` at the point, which Remark 1.6 says may be dropped; and one function on `[0,∞)` that is BUC on each strip (Q5). Mathlib has `IsLocalMax` and no strict version, so the strict maximum is written out.

**The standing assumptions of Chapter 1** are labelled displays, not numbered items, and become bundled hypotheses. Their source labels and lines in `chapter1-HJ.tex`:

| Label | Line | Content | Draft structure |
|---|---|---|---|
| `con:H-Lip` | 817 | `H` is Lipschitz in `p`, and in `x` with constant growing linearly in `\|p\|`, with one constant `C` | `IsLipschitzHamiltonian H C` |
| `con:H-modulus` | 970 | The same with a modulus of continuity | `HasHamiltonianModulus H ω` |
| `con:H-coercive` | 1506 | `H` is BUC on `ℝⁿ × B(0,R)` for each `R`, and coercive uniformly in `x` | `IsCoerciveHamiltonian H` |
| `con:u-0-Perron` | 1689 | The initial datum is `C¹` with bounded `C¹` norm | A hypothesis, not a structure |
| `Lec7-u-0`, `Lec7-coercivity of H` | 1283, 1287 | `C²` data, and the Bernstein coercivity condition | `IsBernsteinHamiltonian H` |
| `Lec11-coercivity of H`, `Lec11-convexity of H` | 2257, 2410 | Smooth superlinear `H`; uniformly convex `H` | For the last batch |

```lean
-- NOT COMPILED. Draft. The book's Lipschitz structure condition, with its constant as a field.
structure IsLipschitzHamiltonian {n : ℕ} (H : 𝔼 n → 𝔼 n → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  lipschitz_x : ∀ x y p, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖
  lipschitz_p : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖
```

## 4. Chapter 1: the first batch

Sections 1.2 to 1.4: the definitions, the differentials, and consistency and stability. Nine items. None needs anything the library lacks, and two are already in the library.

| ID | Item | In readable mathematics | Verdict |
|---|---|---|---|
| `TRAN-1-07` | Definition 1.7 | `D⁺u(x)` and `D⁻u(x)` as above | Library candidate |
| `TRAN-1-08` | Theorem 1.8 | For `f` continuous on an open `Ω` and `x ∈ Ω`: `p ∈ D⁺f(x)` iff there is `φ ∈ C¹(Ω)` with `Dφ(x) = p` such that `f − φ` has a local maximum at `x`. The same for `D⁻` and a local minimum | Library candidate |
| `TRAN-1-10` | Proposition 1.10 | (a) `D⁺f(x) = −D⁻(−f)(x)`. (b) Both sets are convex. (c) Both are nonempty iff `f` is differentiable at `x`, and then both are `{Df(x)}`. (d) For `f` continuous on `Ω`, the points where `D⁺f` is nonempty are dense in `Ω`, and likewise for `D⁻f` | Library candidate |
| `TRAN-1-09` | Definition 1.9 | Viscosity sub-, supersolution and solution of `F(x,u,Du) = 0` in `Ω`, by differentials | Library candidate |
| `TRAN-1-05` | Definition 1.5, with Remark 1.6 | Viscosity sub-, supersolution and solution of the Cauchy problem, by test functions | The book's, with a bridge to the library's definition |
| `TRAN-1-12` | Lemma 1.12 | If `uᵋ → u` locally uniformly on `ℝⁿ`, `φ ∈ C¹`, and `u − φ` has a strict maximum at `x₀`, then for every `r > 0` and all small `ε`, `uᵋ − φ` has a local maximum in `B(x₀,r)`. The same for minima | Library candidate |
| `TRAN-1-15` | Lemma 1.15 | At a point of differentiability of a continuous `u`, `C¹` functions touch `u` strictly from below and from above | In the library: `exists_contDiff_one_touching_above`, `exists_contDiff_one_touching_below` |
| `TRAN-1-16` | Theorem 1.16 | A viscosity solution of the Cauchy problem satisfies the equation at each point of `ℝⁿ × (0,∞)` where it is differentiable | In the library: `viscositySolution_pde_eq_zero_of_differentiableAt`, through the bridge of `TRAN-1-05` |
| `TRAN-1-17` | Theorem 1.17 | If `Hₖ → H`, `u₀,ₖ → u₀` and `uₖ → u` locally uniformly, and each `uₖ` is a viscosity solution of the Cauchy problem for `Hₖ` and `u₀,ₖ`, then `u` is one for `H` and `u₀` | Library candidate |

Draft signatures, **not compiled**:

```lean
-- NOT COMPILED. Drafts. Names follow Mathlib's conventions and are not final.

/-- Theorem 1.8, for the superdifferential. -/
theorem mem_superdifferential_iff_exists_contDiffOn_isLocalMax {n : ℕ} {Ω : Set (𝔼 n)}
    (hΩ : IsOpen Ω) {f : 𝔼 n → ℝ} (hf : ContinuousOn f Ω) {x : 𝔼 n} (hx : x ∈ Ω) (p : 𝔼 n) :
    p ∈ superdifferential f x ↔
      ∃ φ : 𝔼 n → ℝ, ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x

/-- Proposition 1.10 (a). -/
theorem superdifferential_eq_neg_subdifferential_neg {n : ℕ} (f : 𝔼 n → ℝ) (x : 𝔼 n) :
    superdifferential f x = -subdifferential (fun y => -f y) x

/-- Proposition 1.10 (b). -/
theorem convex_superdifferential {n : ℕ} (f : 𝔼 n → ℝ) (x : 𝔼 n) :
    Convex ℝ (superdifferential f x)

/-- Proposition 1.10 (c). -/
theorem nonempty_superdifferential_and_subdifferential_iff {n : ℕ} (f : 𝔼 n → ℝ) (x : 𝔼 n) :
    ((superdifferential f x).Nonempty ∧ (subdifferential f x).Nonempty) ↔ DifferentiableAt ℝ f x

theorem superdifferential_eq_singleton_of_differentiableAt {n : ℕ} {f : 𝔼 n → ℝ} {x : 𝔼 n}
    (hf : DifferentiableAt ℝ f x) :
    superdifferential f x = {gradient f x} ∧ subdifferential f x = {gradient f x}

/-- Proposition 1.10 (d). -/
theorem subset_closure_nonempty_superdifferential {n : ℕ} {Ω : Set (𝔼 n)} (hΩ : IsOpen Ω)
    {f : 𝔼 n → ℝ} (hf : ContinuousOn f Ω) :
    Ω ⊆ closure {x ∈ Ω | (superdifferential f x).Nonempty}

/-- Lemma 1.12, for maxima, for a sequence `uₖ → u`. -/
theorem eventually_exists_isLocalMax_of_tendstoLocallyUniformly {n : ℕ} {u : 𝔼 n → ℝ}
    {uₖ : ℕ → 𝔼 n → ℝ} (hu : Continuous u) (huₖ : ∀ k, Continuous (uₖ k))
    (hlim : TendstoLocallyUniformly uₖ u Filter.atTop) {φ : 𝔼 n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ : 𝔼 n} (hmax : ∀ᶠ y in 𝓝[≠] x₀, u y - φ y < u x₀ - φ x₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in Filter.atTop, ∃ x ∈ Metric.ball x₀ r, IsLocalMax (fun y => uₖ k y - φ y) x

/-- Theorem 1.17, for subsolutions. -/
theorem IsViscositySubsolutionCauchy.of_tendstoLocallyUniformly {n : ℕ}
    {H : 𝔼 n → 𝔼 n → ℝ} {Hₖ : ℕ → 𝔼 n → 𝔼 n → ℝ} {u₀ : 𝔼 n → ℝ} {u₀ₖ : ℕ → 𝔼 n → ℝ}
    {u : ℝ × 𝔼 n → ℝ} {uₖ : ℕ → ℝ × 𝔼 n → ℝ}
    (hH : TendstoLocallyUniformly (fun k (z : 𝔼 n × 𝔼 n) => Hₖ k z.1 z.2)
      (fun z => H z.1 z.2) Filter.atTop)
    (hu₀ : TendstoLocallyUniformly u₀ₖ u₀ Filter.atTop)
    (hu : TendstoLocallyUniformlyOn uₖ u Filter.atTop (Set.Ici 0 ×ˢ Set.univ))
    (hsub : ∀ k, IsViscositySubsolutionCauchy (Hₖ k) (u₀ₖ k) (uₖ k))
    (hreg : ∀ T > 0, (∃ C, ∀ t ∈ Set.Ico 0 T, ∀ x, |u (t, x)| ≤ C) ∧
      UniformContinuousOn u (Set.Ico 0 T ×ˢ Set.univ)) :
    IsViscositySubsolutionCauchy H u₀ u
```

Three remarks on these drafts.

- **Lemma 1.12** is stated in the book for a family indexed by `ε → 0+`, with the conclusion that there are local maxima `x_ε` near `x₀` and a subsequence along which they converge to `x₀`. The draft says that for every radius there are, eventually, local maxima within it, which gives the book's conclusion and is what its uses need. It is stated for a sequence. Both are deviations in form, to confirm (Q6).
- **Theorem 1.17** as printed does not say in what class the limit `u` lies. Definition 1.5 requires BUC on each strip, and a locally uniform limit of BUC functions need not be bounded or uniformly continuous. The draft adds the hypothesis `hreg`. This is a hypothesis the book does not print, so it is a question for the owner (Q7), not a decision: the alternative is to take the class out of the definition.
- **Proposition 1.10 (d)** is stated here as density. The book also says the two sets are nonempty, which holds when `Ω` is nonempty.

**After the first batch,** in the book's order and not yet drafted:

| Batch | Sections | Items | Needs first |
|---|---|---|---|
| 2 | 1.5, 1.6: comparison and uniqueness | Theorems 1.18 and 1.23, Lemma 1.22, Corollaries 1.20 and 1.24 | Batch 1. Remark 1.21's variants are stated as discussion, and each needs its exact statement agreed |
| 3 | 1.8 to 1.10: Perron, Lipschitz estimates, finite speed | Lemmas 1.29, 1.32, 1.33, 1.40, 1.41, Theorems 1.30, 1.31, 1.34, 1.36, 1.38, 1.39 | Batch 2. Theorem 1.34 needs discontinuous solutions by envelopes, or the continuity its proof assumes (Q8) |
| 4 | 1.3, 1.7, 1.11, 1.12: vanishing viscosity | Theorems 1.13, 1.25, 1.42, 1.46, 1.47, Corollary 1.28, Lemmas 1.44, 1.48 | Batches 1 to 3, and the form of the existence hypotheses (Q9) |

## 5. What each chapter needs from the library

"Found" means the declaration was found by searching the sources on 23 November 2026 and its file opened. "Not found" means the searches listed in the inventory found nothing. "Not searched" means exactly that.

| Chapter | Needs | State |
|---|---|---|
| **1** | Bounded uniformly continuous functions | Mathlib: `UniformContinuousOn`, `BoundedContinuousFunction`. Found |
| | Arzelà–Ascoli | Mathlib: `BoundedContinuousFunction.arzela_ascoli`. Found |
| | Rademacher's theorem | Mathlib: `LipschitzWith.ae_differentiableAt`. Found |
| | Touching by `C¹` functions; consistency | Library: `ViscosityBasics.lean`. Found |
| | Fréchet sub- and superdifferentials | Library has `IsSupergradient` only. To add |
| | Static viscosity solutions, comparison, Perron's method | Not found. To add, in `PDEBase/HamiltonJacobi/` |
| | Smooth solutions of the viscous equations on `ℝⁿ`; the adjoint equation's fundamental solution | Not found. The book cites them. Hypotheses in batch 4 |
| | Maximum principle on `ℝⁿ` for the linearized parabolic equation | Library: `heat_cauchy_maximum_principle` (`lean/PDEBase/Parabolic/HeatCauchyMaximum.lean:880`) is for the heat equation. The general case: not found |
| **2** | Legendre transform, biconjugation, superlinearity | Library: `AnalysisBase.Convex.conjugate`, `fenchel_moreau`, and for functions of `p` alone the four theorems of `HopfLaxSolution.lean`. TauCeti: `fenchelConjugate` and `Analysis/Convex/Superlinear.lean`. Found. A Legendre transform in `p` with a parameter `x`, uniform in `x`: to add |
| | Hopf–Lax formula | Library: `hopfLax` and its theorems. Found. That it is the viscosity solution: to add |
| | Dynamic programming, value function | Library: `PDEBase/Control/`, for the Tonelli setting with power growth and a terminal cost. Found. The book's discounted infinite-horizon problem with a compact control set, and its initial-cost form: to add |
| | Controlled ODEs with measurable controls | Mathlib's Picard–Lindelöf (`Mathlib/Analysis/ODE/PicardLindelof.lean`) was found; whether it covers a right-hand side only measurable in time was not checked. Grönwall: `dist_le_of_trajectories_ODE`. Found |
| | Absolutely continuous curves | Mathlib: `Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean`. File found, declarations not read |
| | Mollification of Lipschitz functions, Jensen's inequality | Not searched |
| **3** | Non-anticipating strategies, differential games | Not found |
| | Monotone finite difference schemes | Not found. `NumericsBase` has no such chapter |
| **4** | Periodic functions on `ℝⁿ` | Library: `AnalysisBase.Domains.IsPeriodic`. Found |
| | Quasiconvex functions | Mathlib: `QuasiconvexOn`. Found |
| **5** | Almost periodic functions | Not found in Mathlib, TauCeti or the library |
| **6** | Sion's minimax theorem | Mathlib: `Sion.exists_isSaddlePointOn`. Library: `sion_minimax`. Found |
| | Probability measures on a compact space, weak compactness | Mathlib: `CompactSpace (ProbabilityMeasure E)` (`Mathlib/MeasureTheory/Measure/Prokhorov.lean:176`). Found |
| | Riesz–Markov–Kakutani; dual cones in `C(K)` | Mathlib: `Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/`. File found, declarations not read |
| | Minimizers of the action on the torus, and their regularity | Library: `PDEBase.Control.exists_minimizer`, `euler_lagrange_equations`, on `ℝᵈ` under `IsTonelli`. Found. The torus case: to add (Appendix D) |
| **7** | The Euler–Lagrange flow, invariant measures | Mathlib: `MeasureTheory.MeasurePreserving`. Found. The flow of a Tonelli Lagrangian: not found |
| | Semiconcavity | Library: `IsSemiconcaveWith`. Found |
| | The viscous cell problem on the torus | Not found |
| **8** | Fourier series on the torus | Not searched |
| **App. C** | The fundamental theorem of affine geometry | Not found |
| **App. E** | Viscosity boundary conditions | Not found |
| **App. F** | Quadratic sup- and inf-convolution | Library: `infConvolution` is the general one. The quadratic case: to add |

## 6. Proposed tasks for the first batch

These are proposed, not created. A task record names a module and a challenge, and both depend on where the library candidates go (Q1), so records under `tasks/` would be guesses until that is settled. The module root is settled: `Books.Tran2021` (decision D2 of `BOOK_PACKAGES.md`). One task per top-level target, as section 6 of `plan.md` asks, each starting at stage `statement` with a person's review of the definitions.

| ID | Title | Part and chapter | Depends on |
|---|---|---|---|
| `TRAN-1-07` | Fréchet sub- and superdifferentials (Definition 1.7) | Library, if Q1 says so | |
| `TRAN-1-10` | Properties of the differentials (Proposition 1.10), four targets | With `TRAN-1-07` | `TRAN-1-07` |
| `TRAN-1-08` | Differentials and touching `C¹` functions (Theorem 1.8), two targets | With `TRAN-1-07` | `TRAN-1-07` |
| `TRAN-1-09` | Viscosity solutions of static equations (Definition 1.9) | With `TRAN-1-07` | `TRAN-1-07` |
| `TRAN-1-05` | Viscosity solutions of the Cauchy problem (Definition 1.5), and agreement with the library's definition | `Books/Tran2021` | |
| `TRAN-1-12` | Stability of strict extrema (Lemma 1.12), two targets | With `TRAN-1-07` | |
| `TRAN-1-15` | Lemma 1.15, cited from the library | `Books/Tran2021` | |
| `TRAN-1-16` | Theorem 1.16, from the library's theorem | `Books/Tran2021` | `TRAN-1-05` |
| `TRAN-1-17` | Stability of viscosity solutions (Theorem 1.17), two targets | `Books/Tran2021` | `TRAN-1-05`, `TRAN-1-12` |

## 7. Questions for the owner before any Lean is written

**About the package** (the decisions of `BOOK_PACKAGES.md`):

- **D1.** The slug `Tran2021`: confirm the year against the printed book.
- **D2.** Decided by the owner on 23 November 2026: the module root is `Books.Tran2021`. The tool changes it needs are listed in section 4 of `BOOK_PACKAGES.md` and are not made.
- **D3, D4.** One challenge file for each chapter, standing alone, with earlier definitions repeated.
- **D5.** A Part IV in the book of results, and whether printing the whole book's statements needs anyone's agreement.
- **D6.** The registry: `kind = "book"` with a package, or a third kind.
- **D7.** Which items are targets: all numbered lemmas, or only theorems, propositions and corollaries.
- **D8.** Reviews as for a paper.

**About the mathematics:**

- **Q1. Where do the general results live?** The inventory marks 23 items `library-candidate`: the differentials, the static definition, stability, comparison, Perron's method, a.e. subsolutions for convex Hamiltonians. The layering rule says reusable mathematics goes to the library. Proposed: the differentials in `AnalysisBase` beside `IsSupergradient`, the rest in `PDEBase/HamiltonJacobi/`, each with its own note and challenge there, and the book's chapter printing them by reference. The alternative is to prove everything in the book's package first and promote later with `mfg.py move`.
- **Q2. The library's existing definition.** `PDEBase.HamiltonJacobi.IsViscositySubsolution` uses a continuous linear functional for the gradient and globally `C¹` test functions. The book uses vectors and test functions that are `C¹` on the open set. Keep both and prove them equivalent in the book's solution, as proposed, or change the library's? Changing an existing `Spec/`-level definition needs a logged reason.
- **Q3. Order of the variables.** `(t, x)` as in the library, or `(x, t)` as in the book.
- **Q4. Is continuity part of the definition?** The book's definitions are of continuous, or BUC, functions. The library keeps regularity outside the predicate. The drafts bundle it, following the book.
- **Q5. Definition 1.5.** Read "strict max" as a strict local maximum? Read "for each `T > 0`, `u ∈ BUC(ℝⁿ × [0,T))`" as one function on `[0,∞)` that is BUC on each strip? And is the test function's gradient the right reading (finding `TRAN-DEF-TEST-GRADIENT`)?
- **Q6. Lemma 1.12.** Is the form in section 4, for a sequence and with "eventually within every radius", an acceptable statement of the book's lemma?
- **Q7. Theorem 1.17.** The limit's class is not in the printed hypotheses. Add it as a hypothesis, or take the class out of the definition?
- **Q8. Theorem 1.34.** State it with the continuity its proof assumes, or first define discontinuous viscosity solutions by envelopes, which the book uses without a numbered definition?
- **Q9. The viscous results.** State Theorems 1.13, 1.25, 1.42, 1.46 and 1.47 with the existence of smooth solutions, and of the adjoint fundamental solution, as hypotheses, as the book does?
- **Q10. Corollary 2.48.** The statement and its proof disagree (finding `TRAN-COR-2-48-SQUARE`). Formalize the formula the proof gives, with `V²`, and record the deviation?
- **Q11. The author.** Should Hung Tran be told of the two findings and the list of misprints? An agent never marks a finding `confirmed-by-author`.
- **Q12. Exercises and examples.** Out of scope, as proposed, or are some wanted, such as the explicit effective Hamiltonians of Examples 4.17 and Proposition 4.44?

## 8. The first packets for Antigravity (23 November 2026)

The owner asked on 23 November 2026 for packets that Antigravity can work through. A packet in the book's own package cannot be queued yet: a clone is made from `main`, and `main`'s tools refuse a `Books` root (section 4 of `BOOK_PACKAGES.md`). So these sixteen are **library packets**, for the general mathematics the book needs, written in the form of the library's other packets for Antigravity: proof-first, with notes, challenges and audits to follow. They need no change to the tools. The book's package will state the book's numbered items and cite these.

They take the proposed answers to four questions of section 7, which the owner can still change before a packet is delegated: the general results live in the library (Q1); the library's time-dependent definition stays as it is, and the static one takes the gradient as a vector (Q2); time comes first (Q3); continuity stays outside the predicates (Q4). With Q4 so answered, Theorem 1.17 needs no hypothesis on the class of the limit (Q7). Lemma 1.12 is asked for in both forms (Q6).

**Can start now** (each needs only what is on `main`):

| Packet | Items | Where |
|---|---|---|
| `TRAN-FRECHET-DIFFERENTIALS` | Definition 1.7, Proposition 1.10 (a) to (c) | `AnalysisBase/Convex` |
| `TRAN-STRICT-EXTREMA` | Lemma 1.12 | `PDEBase/HamiltonJacobi` |
| `TRAN-SUPERGRADIENT-LIPSCHITZ` | Lemma 1.33. The book leaves its proof as an exercise | `AnalysisBase/Convex` |
| `TRAN-SUP-CONVOLUTION` | Definition F.1, Proposition F.2 | `AnalysisBase/Convex` |
| `TRAN-AFFINE-COLLINEATION` | Lemma C.9. The book gives no proof | `AnalysisBase/Convex` |
| `TRAN-ALMOST-PERIODIC` | Definition 5.1, Example 5.2 | `AnalysisBase/FunctionalAnalysis` |
| `TRAN-CONTROLLED-ODE` | Lemma 2.2 | `PDEBase/Control` |
| `TRAN-CONTROL-HAMILTONIAN` | Theorem 2.4 | `PDEBase/Control` |
| `TRAN-LAGRANGIAN-PARAMETER` | Theorem 2.16 with a parameter, Lemma 2.20 | `PDEBase/HamiltonJacobi` |
| `TRAN-LIPSCHITZ-MOLLIFICATION` | The mollification steps of the proof of Theorem 2.32 | `AnalysisBase/Sobolev` |
| `TRAN-HOPF-LAX-VISCOSITY` | Theorem 2.26, existence, for a Lipschitz initial datum | `PDEBase/HamiltonJacobi` |

**After the packet named has landed** (the clone needs its Lean):

| Packet | Items | Needs |
|---|---|---|
| `TRAN-FRECHET-TOUCHING` | Theorem 1.8 | `TRAN-FRECHET-DIFFERENTIALS` |
| `TRAN-FRECHET-DENSITY` | Proposition 1.10 (d) | `TRAN-FRECHET-DIFFERENTIALS` |
| `TRAN-STATIC-VISCOSITY` | Definition 1.9, with consistency | `TRAN-FRECHET-DIFFERENTIALS` |
| `TRAN-VISCOSITY-STABILITY` | Theorem 1.17, for the library's definitions | `TRAN-STRICT-EXTREMA` |
| `TRAN-FINITE-SPEED` | Theorem 1.39, Lemmas 1.40 and 1.41 | `VISCOSITY-UNIQUENESS` |

Lemma 2.2, Theorem 2.4 and Lemmas 1.40 and 1.41 have the verdict `book` in the inventory. They are queued as library work all the same, because they are general and the library packets that follow use them. The inventory's verdicts are not changed here.

**Found while writing these.** Lemma 1.22 and Theorem 1.23, the comparison principle for the Cauchy problem, are already proved for the library's definitions by the packet `VISCOSITY-UNIQUENESS` (from Evans, Section 10.2), which is finished and waits to land: `viscositySubsolution_terminal_max`, `viscosity_comparison` and `viscositySolution_unique`. The inventory, written before, calls them library candidates. `lean/AnalysisBase/Convex/LegendreParameter.lean` has a Legendre transform with a parameter, in one dimension and under smoothness: section 5 above says there is none.

**Next, not written yet,** each after the static definition has landed: the equivalence of Definition 1.9 with test functions; the comparison principle for the static problem (Theorem 1.18, Corollary 1.20); the supremum of subsolutions (Lemma 1.29); Lipschitz regularity for coercive `H` (Lemma 1.32); Perron's method (Theorem 1.30); almost-everywhere subsolutions for convex `H` (Theorems 2.32 and 2.34); the sup-convolution of a subsolution (Example F.3).

## 9. The second batch of packets (24 November 2026)

The eleven packets of section 8 that could start were finished by Antigravity between 23 and 24 November, each with nothing left unproved by its own report. Fifteen more are drafted here, in the same form. Each is delegated only after the packets it names have landed.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-VANISHING-VISCOSITY` | Theorem 1.13, with the smooth solutions and their bounds as hypotheses, as the book has them | `TRAN-STRICT-EXTREMA` |
| `TRAN-PERRON-CAUCHY` | Theorem 1.34, with the continuity its proof assumes as a hypothesis (Q8) | `TRAN-STRICT-EXTREMA` |
| `TRAN-DISCOUNTED-VALUE` | The discounted value function, its bound, Theorem 2.6 | `TRAN-CONTROLLED-ODE` |
| `TRAN-CAUCHY-VALUE` | Definition 2.22, Theorem 2.24 | `TRAN-LAGRANGIAN-PARAMETER` |
| `TRAN-LEGENDRE-CHARACTERIZATION` | Lemmas C.2 to C.8, Theorem C.1 | `TRAN-AFFINE-COLLINEATION` |
| `TRAN-DISCOUNTED-REGULARITY` | Theorem 2.9 | `TRAN-DISCOUNTED-VALUE` |
| `TRAN-CAUCHY-VALUE-VISCOSITY` | Theorem 2.25 | `TRAN-CAUCHY-VALUE` |
| `TRAN-STATIC-TEST-FUNCTIONS` | Definition 1.9 by test functions | `TRAN-STATIC-VISCOSITY`, `TRAN-FRECHET-TOUCHING` |
| `TRAN-STATIC-COMPARISON` | Theorem 1.18, Corollary 1.20 | `TRAN-STATIC-VISCOSITY` |
| `TRAN-STATIC-LIPSCHITZ` | Lemma 1.32 | `TRAN-STATIC-VISCOSITY` |
| `TRAN-SUP-CONVOLUTION-SUBSOLUTION` | Example F.3 | `TRAN-STATIC-VISCOSITY` |
| `TRAN-STATIC-SUPREMUM` | Lemma 1.29 | `TRAN-STATIC-TEST-FUNCTIONS` |
| `TRAN-AE-SUBSOLUTIONS` | Theorem 2.32 | `TRAN-STATIC-TEST-FUNCTIONS` |
| `TRAN-PERRON-STATIC` | Theorem 1.30 | `TRAN-STATIC-SUPREMUM`, `TRAN-STATIC-LIPSCHITZ` |
| `TRAN-SUBGRADIENT-SOLUTIONS` | Theorem 2.34, Corollary 2.36 | `TRAN-AE-SUBSOLUTIONS` |

The first five need only packets of section 8 that are finished. The chain through the static definition is four landings deep, so it takes several days however fast each packet is.

**One hypothesis runs through the control packets.** `TRAN-CONTROLLED-ODE` proved uniqueness of the trajectory of a measurable control and left existence out, because Mathlib's Picard–Lindelöf theorem needs more than measurability in time. `TRAN-DISCOUNTED-VALUE` and what follows it take existence as a stated hypothesis. A packet for Carathéodory existence would remove it, and is not written.

**Left out on purpose:** Theorem 1.31 and the uniqueness half of Theorem 2.26, which need the local variants of the comparison principle that Remark 1.21 only discusses; Theorem 2.3's uniqueness, the same; Appendix D, where the library's whole-space results must first be compared with the torus case.

## 10. The third batch of packets (25 November 2026)

By 25 November twenty of the thirty-three packets of sections 8 and 9 had landed, among them the static definition, Theorem 1.8, Theorems 1.13, 1.17, 1.34 and 1.39, and two that Sonnet agents wrote: existence of the trajectory of a measurable control (`TRAN-CONTROLLED-ODE-EXISTENCE`, which removes the hypothesis of section 9) and Appendix D, Theorem D.1 with Lemmas D.2 to D.5 (`TRAN-ACTION-MINIMIZERS`). Ten more packets are drafted here, in the same form. Eight need only what is on `main`.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-CAUCHY-TIME-LIPSCHITZ` | Theorem 1.36, the three steps of its proof, as an estimate for a solution between the two barriers | |
| `TRAN-ISAACS-HAMILTONIANS` | Lemmas 3.3 and 3.10 | |
| `TRAN-MONOTONE-SCHEMES` | Theorem 3.16, with the schemes of Section 3.4 | |
| `TRAN-PERIODIC-INTEGRAL-BOUND` | Lemma 6.24 | |
| `TRAN-MECHANICAL-LEGENDRE` | Examples 2.1, 2.12 and 2.15 | |
| `TRAN-ALMOST-PERIODIC-HAMILTONIAN` | Definition 5.3, Example 5.4 | |
| `TRAN-FRONT-BALL` | Corollary 2.29, proved directly | |
| `TRAN-BOUNDARY-VISCOSITY` | Definition E.1, Examples E.2, E.4 and E.6 | |
| `TRAN-SCHEME-EXAMPLES` | Examples 3.17 to 3.19 | `TRAN-MONOTONE-SCHEMES` |
| `TRAN-DISCOUNTED-VISCOSITY` | Theorem 2.11 | `TRAN-DISCOUNTED-VALUE`, `TRAN-STATIC-TEST-FUNCTIONS` |

`TRAN-MONOTONE-SCHEMES` and `TRAN-SCHEME-EXAMPLES` open the folder `lean/NumericsBase/Schemes/`, which `book/structure.toml` already lists.

**Where the book has no proof to follow.** Step 3 of Theorem 1.36 and Theorem 2.28 are exercises, and so is Theorem 1.38. `TRAN-CAUCHY-TIME-LIPSCHITZ` asks for Step 3 only if a short argument gives it. `TRAN-FRONT-BALL` proves Corollary 2.29 directly, by the semigroup property and the library's uniqueness theorem, and leaves Theorem 2.28 out. Theorem 1.38 is not queued.

**Existence is still not claimed for the Cauchy problem.** Theorem 1.34 landed with the continuity of the Perron supremum as a hypothesis (Q8), so Theorem 1.36 is queued as a Lipschitz estimate for any solution between the barriers, not as an existence theorem. Removing the hypothesis needs a comparison principle for semicontinuous functions (Remark 1.35), which the library does not have: a packet for it is not written.

**Left out on purpose:** Theorem D.6, of which the book gives a sketch; Theorem 1.25 and what rests on it (Corollary 1.28, Theorem 1.42), which need a maximum principle for the viscous equation on the whole space; the differential games of Sections 3.1 to 3.3 beyond the two lemmas above, which need the strategies defined first; the maximal subsolutions of Section 2.6, which wait for `TRAN-STATIC-SUPREMUM`.

## 11. The fourth batch of packets (28 November 2026)

By 28 November forty of the forty-three packets of sections 8 to 10 had landed, and the other three (`TRAN-PERRON-STATIC`, `TRAN-SCHEME-EXAMPLES`, `TRAN-SUBGRADIENT-SOLUTIONS`) were with Antigravity. Ten more are drafted here, in the same form. Six need only what is on `main`.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-STATIC-COMPARISON-LIPSCHITZ` | Remark 1.21, item 3: comparison when one of the two functions is Lipschitz, for `H` uniformly continuous on bounded sets of momenta | |
| `TRAN-METRIC-SUBSOLUTIONS` | Definitions 2.38 and 2.44, Remark 2.40, Corollary 2.41, Theorem 2.45 (ii), the Lipschitz part of Theorem 2.39 | |
| `TRAN-EIKONAL-EXAMPLES` | Example 1.4 with Exercise 1 (a), Exercises 6 and 7 | |
| `TRAN-EIKONAL-DISTANCE` | Exercise 8: the distance to the boundary solves the eikonal equation | |
| `TRAN-HOPF-LAX-ENVELOPE` | Example 2.27, first item; the affine solutions and their envelopes; Corollary 2.37 as a formula | |
| `TRAN-TERMINAL-VISCOSITY` | Definition 3.1, Remark 3.2, Definition 3.5, Example 3.7 | |
| `TRAN-CELL-CONSTANT` | Theorem 4.3, uniqueness of the constant | `TRAN-STATIC-COMPARISON-LIPSCHITZ` |
| `TRAN-PERRON-STATIC-UNIQUE` | Theorem 1.31 | `TRAN-STATIC-COMPARISON-LIPSCHITZ`, `TRAN-PERRON-STATIC` |
| `TRAN-MAXIMAL-SUBSOLUTION-EXAMPLES` | Example 2.42, and the case `V(0) > 0` of Proposition 2.43 | `TRAN-METRIC-SUBSOLUTIONS` |
| `TRAN-CELL-PROBLEM` | Theorem 4.3, existence, and Definition 4.4 | `TRAN-CELL-CONSTANT`, `TRAN-PERRON-STATIC-UNIQUE` |

**The comparison variant opens Chapter 4.** Sections 9 and 10 left out Theorem 1.31 and everything on the torus because the library's comparison principle for the static equation needs Lipschitz conditions on `H` for all momenta, which a coercive `H` does not satisfy. Item 3 of Remark 1.21 removes them when one of the two functions is Lipschitz. The book gives it as a sketch, a change to the proof of Theorem 1.18, and `TRAN-STATIC-COMPARISON-LIPSCHITZ` asks for that change. Theorem 1.31 and the cell problem follow from it, the cell problem three landings later.

**The torus is not used.** The cell problem is stated for `ℤⁿ`-periodic functions on `ℝⁿ`, with the equation in `ℝⁿ`, as the book's own proof works. The effective Hamiltonian is defined only once both halves of Theorem 4.3 are proved.

**Where the book has no proof to follow.** Exercises 1, 6, 7 and 8 are exercises. The formula of Example 2.42 is called not hard to see. The time-reversal lemma of `TRAN-TERMINAL-VISCOSITY`, which ties Definition 3.1 to the library's definition for initial value problems, is not in the book at all. Each packet says so and asks for the argument in the report.

**A gap in Section 2.6.** The book works with levels `μ ≥ μ_*`, which assumes that the infimum `μ_*` of the levels with a Lipschitz subsolution is itself such a level, and does not prove it. `TRAN-METRIC-SUBSOLUTIONS` states its results for a level that has a Lipschitz subsolution.

**The heuristic of the Hopf–Lax section.** The book treats the functions `t L((x − y)/t) + u₀(y)` as solutions with a datum that is infinite off one point, and Corollary 2.37 as a solution with a datum infinite off a compact set; the inventory already marks 2.37 as imprecise. `TRAN-HOPF-LAX-ENVELOPE` asks for the identities and not for those claims.

**Left out on purpose:** that `m_μ` is a viscosity solution away from the vertex (Theorem 2.39, Theorem 2.45 (i)) and the case `V(0) = 0` of Proposition 2.43, which need Perron's method off a point and wait for `TRAN-PERRON-STATIC` to show what can be reused; the representation formulas of Section 2.6 (Theorem 2.47 and after), which need the same; the Hopf formula (Theorem 3.14), whose proof goes through the differential games; Appendix G, which rests on Aubry–Mather theory; Appendix B, since Sion's theorem is already `sion_minimax` in `lean/AnalysisBase/Convex/Minimax.lean`.

## 12. The fifth batch of packets (28 November 2026)

The ten packets of section 11 were merged the same day and six of them delegated. Five more are drafted here, from Chapters 4 to 7 and Appendix D. All five need only what is on `main`.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-ACTION-INEQUALITY` | Lemma 6.14, Remark 6.15, Theorem 6.27: a Lipschitz periodic function is a subsolution if and only if the action inequality holds along every Lipschitz curve | |
| `TRAN-LAX-OLEINIK-SEMIGROUP` | Definition 7.3, Lemma 7.4 | |
| `TRAN-MINIMIZER-REGULARITY` | Theorem D.6, Definition 7.1, Lemma 7.2 | |
| `TRAN-EVALUATION-CONES` | Lemmas 6.1, 6.2 and 6.5; Proposition 6.7 without measures | |
| `TRAN-CORRECTOR-EXAMPLES` | Examples 4.41, 4.42 and 4.43, the uniqueness part of Proposition 4.44, Example 5.9 | |

**What the survey found.** Chapters 4 to 8 were read against `main` for items that do not need the effective Hamiltonian. Most that looked free had landed already with earlier packets: Lemmas 3.3 and 3.10, Examples 5.4, E.2, E.4 and E.6, Lemma 6.24, and Appendix D up to Lemma D.5. These five are what is left. Everything else in Chapters 4 to 8 is a statement about `H̄`, about solutions of the cell problem, or about measures on the torus, and waits for `TRAN-CELL-PROBLEM`.

**A level `c` stands for `H̄(p)`.** Lemma 6.14 and Theorem 6.27 are written in the book with `H̄(p)` on the right-hand side and use nothing about it. `TRAN-ACTION-INEQUALITY` states them for an arbitrary level. In the same way `TRAN-CORRECTOR-EXAMPLES` exhibits periodic solutions with a named constant where the book says "so `H̄(p) = 0`".

**Where the book has no proof to follow.** Lemma 7.4 is said to hold by the theory of the Cauchy problem, with no proof. Theorem D.6 has a sketch that starts from the Euler–Lagrange equation "by the Calculus of Variations theory", which for a minimizer that is only absolutely continuous is the main step; the library has that step for the free-endpoint problem (`lean/PDEBase/Control/FirstVariation.lean`), and the packet asks for it to be adapted to fixed endpoints. Lemma 6.5 is omitted as straightforward. Example 4.43 says "it is clear". Each packet says so.

**Lemma 6.1 proves the midpoint only.** The book shows that the midpoint of two elements of `F_λ` is in `F_λ` and concludes convexity. The same computation gives every convex combination, and the packet asks for that.

**Measures are left for later.** The dual cones of Chapter 6 are sets of Radon measures on the torus times a ball. `TRAN-EVALUATION-CONES` states Proposition 6.7 and the positivity remark for linear functionals, so that they apply to measures once those are set up, and leaves out Theorems 6.3 and 6.6.

**Left out on purpose:** the differential games (Theorems 3.4, 3.8, 3.9, 3.11, 3.13), which need definitions of strategies and values that no packet has yet set up and deserve a batch of their own; the minima of solutions in the examples of Section 4.11 unless Corollary 2.36 has landed with `TRAN-SUBGRADIENT-SOLUTIONS`; the first half of Proposition 4.44, an exercise about `H̄`; Theorem 7.5, which needs the cell problem.

## 13. The sixth batch of packets: the differential games (29 November 2026)

The five packets of section 12 were merged and delegated on 28 November. This batch is Sections 3.1 and 3.2, a chain of four packets. Only the first can start from `main`.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-GAME-VALUES` | The setting of Section 3.1: controls, trajectories, payoff, non-anticipating strategies, the lower and upper values; the bound and the space-Lipschitz part of Proposition 3.9; Exercise 35 | |
| `TRAN-GAME-DPP` | Theorem 3.8; the time-Lipschitz part of Proposition 3.9 (Exercise 36) | `TRAN-GAME-VALUES` |
| `TRAN-GAME-ISAACS` | Theorem 3.4, the order `V ≤ U`, Corollary 3.6 | `TRAN-GAME-DPP`, `TRAN-TERMINAL-VISCOSITY` |
| `TRAN-GAME-REPRESENTATION` | Theorem 3.11, Remark 3.12, Theorem 3.13 | `TRAN-GAME-ISAACS` |

**The first packet is definitions.** Its choices decide how hard the other three are, so it is asked to write the proposal first and to make restriction and gluing of controls and strategies easy. The game's equation is the controlled equation of Chapter 2 with the control set `A × B`, already in `lean/PDEBase/Control/ControlledODE.lean` and `ControlledODEExistence.lean`. Controls stay measurable functions, with almost everywhere equality in the non-anticipating condition, and no quotient.

**Where the book has no proof to follow.** The book proves each result for one of the two values and says the other is similar; both are asked. The time-Lipschitz bound of Proposition 3.9 is Exercise 36. In the proof of Theorem 3.4 the control of II and the strategy of I that contradict the dynamic programming principle are introduced with "we can find": the packet says how, a constant control in one half and a finitely-valued Borel selection in the other.

**A step missing in the proof of Theorem 3.11.** The book says the lower Hamiltonian of the auxiliary game is `H`, by Lemma 3.10, and applies Theorem 3.4. Lemma 3.10 gives the equality only for momenta of norm at most `R`. The argument that closes it, and that the packet asks for: the solution is Lipschitz in `x` with constant `R`, so test functions touch it only with gradients of norm at most `R`, so it also solves the lower Isaacs equation, which has one solution. This is not a misprint and is not in the misprint list.

**Weakened on purpose.** Theorems 3.11 and 3.13 are stated for a given solution with a given Lipschitz constant in `x`. The book's coercivity assumption serves only to have that constant, and is dropped.

**Left out:** the Hopf formula (Theorem 3.14), which is next once `TRAN-GAME-REPRESENTATION` has landed.

## 14. The viscous results of Chapter 1: two decisions and a route (29 November 2026)

Question 9 of section 7 is answered. The owner decided on 29 November 2026:

- **Existence is proved, not assumed.** The book takes from the literature the existence of smooth solutions of the viscous equations (line 1295 of `chapter1-HJ.tex`, and "the unique bounded, smooth solution" of the static equation at line 1434) and of the fundamental solution of the adjoint equation with three listed properties (lines 2306 to 2316). All of it is to be proved in the library from scratch. Theorems 1.25, 1.42, 1.46 and 1.47, Corollary 1.28 and Lemmas 1.44 and 1.48 are then stated for the solutions the library constructs, with no existence hypothesis.
- **The maximum principle on the whole space is a library result.**

**What the library has** (`lean/PDEBase/Parabolic/`, `Elliptic/`): the heat kernel and the Cauchy problem for bounded continuous data; `L^p` and gradient bounds for the heat semigroup; Duhamel's formula for a forcing with compact support; maximum and comparison principles on bounded cylinders and bounded domains; the maximum principle on the whole space for the heat equation alone. `exists_vanishing_viscosity_limit` (Theorem 1.13) already takes the viscous solutions and their bounds as hypotheses, which is the right form: the work below supplies them.

**The route, in stages.** Each stage is one or two packets; only stage 1 is drafted.

| Stage | Content | State |
|---|---|---|
| 1 | Comparison on the whole space, parabolic and static; the heat semigroup on bounded functions and Duhamel's formula for bounded forcing | Three packets, below |
| 2 | Local existence for `u_t + H(x, Du) = ε Δu` by a contraction for Duhamel's formula, in the space of functions bounded with their first two space derivatives | Waits for stage 1 and for the decision below |
| 3 | Global existence: the bounds of stage 1 and of Theorem 1.25 prevent blow-up, so the local solution continues | After stage 2 |
| 4 | Theorem 1.25 (Bernstein), then existence in Theorem 1.13 with no hypothesis on the viscous solutions | After stage 3 |
| 5 | The static viscous equation: existence, the gradient bound (an exercise in the book), Corollary 1.28, Theorem 1.42 | After stage 4, or by its own fixed point |
| 6 | The adjoint equation: a fundamental solution with the three properties; Lemmas 1.44 and 1.48, Theorems 1.46 and 1.47 | Last; the largest piece |

| Packet | Content | Needs landed |
|---|---|---|
| `TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON` | Linear maximum principle and comparison for bounded solutions of the viscous equation on `ℝⁿ × [0, T]`; Step 1 of Theorem 1.25 | |
| `TRAN-ELLIPTIC-WHOLE-SPACE-COMPARISON` | The same for the static viscous equation; uniqueness and the bound by `sup |H(·, 0)|` | |
| `TRAN-HEAT-BOUNDED-DUHAMEL` | The heat semigroup on bounded functions with bounded derivatives; Duhamel's formula for a bounded forcing with bounded gradient | |

**Two places where the book's proof of Theorem 1.25 is formal.** Both matter once existence is proved and not assumed.

- Step 1 differentiates the equation in `t` and applies comparison to `u_t`. That needs `u_t` to be `C²` in `x`. The same bound follows with no extra regularity by comparing `u` with its translate in time and with the book's barriers, and `TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON` asks for that form.
- Step 2 differentiates the equation in `x`, which needs third derivatives of `u` in `x`. The book assumes `H ∈ C²` and calls the solution "smooth enough".

**A decision still needed, before stage 2 is drafted.** With `H ∈ C²` only, third derivatives of the solution come from Schauder estimates (Hölder spaces), which the library does not have. The alternatives:

1. Prove existence and Theorem 1.25 for `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)`, by the contraction in spaces of functions with bounded derivatives, which needs no Hölder theory. This is a stronger hypothesis than the book's. Section 1.12 already assumes `H ∈ C^∞`.
2. Build the Hölder theory of the heat potential first, and keep the book's `H ∈ C²`. Larger, and useful to the rest of the library.
3. Do 1 now and replace it by 2 later.

Stage 1 is the same under all three.

**Decided by the owner on 30 November 2026: alternative 3.** Existence and Theorem 1.25 are proved now for `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)`, and the Hölder theory replaces that hypothesis later. The packets state the hypothesis on `H` in one place so that it can be weakened there.

Stages 2 to 4 are drafted on that basis, as a chain behind stage 1:

| Packet | Content | Needs landed |
|---|---|---|
| `TRAN-VISCOUS-HJ-LOCAL-EXISTENCE` | Stage 2: a contraction for Duhamel's formula among functions bounded with two space derivatives; the fixed point is a classical solution, unique, with a time of existence that depends only on the bounds of the datum | `TRAN-HEAT-BOUNDED-DUHAMEL`, `TRAN-PARABOLIC-WHOLE-SPACE-COMPARISON` |
| `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` | Stage 3: third derivatives in `x` for positive time; a bound for `D²u` from a bound for `Du`; continuation to any time given a gradient bound | `TRAN-VISCOUS-HJ-LOCAL-EXISTENCE` |
| `TRAN-BERNSTEIN-CAUCHY` | Stage 4: Theorem 1.25; global existence; Theorem 1.13 with nothing assumed about the viscous solutions | `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` |

**A third formal step in the proof of Theorem 1.25.** After the two listed above, the book assumes that `ψ = ½|Du|²` attains its maximum over `ℝⁿ × [0, T]` (lines 1369 to 1373). On the whole space it need not. `TRAN-BERNSTEIN-CAUCHY` asks for the usual remedy, a maximum of `ψ − δ(|x|² + Kt)` and `δ → 0`.

**The range of `ε`.** The theorem says the constant is independent of `ε ∈ (0, 1)`; its proof uses `ε < 1/n` (line 1356). The packet states the result for `ε < 1/n` and asks the worker to propose a misprint row if the wider range is not proved.

Stages 5 and 6, the static viscous equation and the adjoint fundamental solution, are not drafted.

## 15. Chapter 4 opens: the ninth batch (1 December 2026)

On 30 November the owner asked for the remaining work to be done with Claude agents, Sonnet where possible. The seven unstarted packets were reassigned from Antigravity to Claude and proved by Sonnet workers, and three more that they unblocked were delegated the same way. By 1 December the cell problem was on `main`: Theorem 4.3 in full, with `effectiveHamiltonian hH p` defined as the unique constant (`CellProblem.lean`, `CellProblemExistence.lean`). That opens Chapter 4, and this batch is its first wave, assigned to Claude.

| Packet | Items | Needs landed |
|---|---|---|
| `TRAN-HBAR-BASIC` | The exercise on the rate of the discounted approximation, Corollary 4.6, the rough bounds, Theorem 4.9, Corollary 4.10 | |
| `TRAN-HBAR-INF-SUP` | Theorem 4.11 | |
| `TRAN-HBAR-CONVEX` | Theorems 4.13, 4.14, 4.18, Corollary 4.15, Lemma 4.21 | `TRAN-HBAR-INF-SUP` |
| `TRAN-HBAR-LARGE-TIME` | Theorem 4.12, first proof, for a given solution | |
| `TRAN-HOMOGENIZATION-CAUCHY` | Theorem 4.7: the limit solves the effective equation; full convergence under a Lipschitz condition in `p` and equi-Lipschitz bounds | `TRAN-HBAR-BASIC` |
| `TRAN-HBAR-ONE-DIM` | Example 4.17; the formula of Proposition 4.44 (an exercise) | |

**Hypotheses the library still lacks.** Theorems 4.7 and 4.12 are about solutions of Cauchy problems whose existence the book takes from Chapter 1. The library proves existence for the Cauchy problem only in special cases, so the packets take the solutions as hypotheses. In Theorem 4.7 an equi-Lipschitz bound replaces the book's appeal to Theorem 1.36, and the full convergence uses a Lipschitz condition in `p`, which makes `H̄` Lipschitz and gives the effective equation a comparison principle. Theorem 4.12 needs a comparison principle for a Hamiltonian that is only continuous, coercive and periodic, with one function Lipschitz; the packet asks for it if the library has none.

**Left out of this wave:** the quasiconvex Corollary 4.19, whose inf-max formula the book does not prove; flat parts and the nonconvex examples of Sections 4.5 and 4.6, which come next; the rates of Section 4.7, which need Lemma 4.38.

**A packet split (1 December 2026).** `TRAN-HEAT-BOUNDED-DUHAMEL` proved the semigroup bounds, the passage of derivatives and uniqueness, but its one file had no room for Duhamel's formula with bounded forcing. That item is now `TRAN-HEAT-DUHAMEL-FORCING`, with the worker's plan, and `TRAN-VISCOUS-HJ-LOCAL-EXISTENCE` depends on it as well.


## 16. The viscous results of Chapter 1: four more decisions (7 December 2026)

A reading of the eight viscous items against the library on 7 December 2026 (stage 1 landed, stage 2 in progress) changed the route of section 14. The owner decided the same day:

- **A zeroth-order term joins stages 2 to 4.** The equation of those stages becomes `u_t + λ u + H(x, Du) = ε Δu` with `λ ≥ 0`, and `λ = 0` is the book's. The static equation `u + H(x, Du) = ε Δu` of Corollary 1.28 and Theorem 1.42 is not solved by a contraction: its solution is the limit as `t → ∞` of the evolution with `λ = 1`. Stage 2 gains the term in a commit after its `λ = 0` proof compiles.
- **Theorem 1.25 is stated for `ε < 1/n`.** The book states it for `ε ∈ (0, 1)`, and its proof uses `ε < 1/n` (line 1356). The note says so, the misprint list gets the row, and nothing later needs the wider range, since vanishing viscosity uses small `ε` only.
- **Section 1.12, the nonlinear adjoint method, waits for `v0.2`:** Lemmas 1.44 and 1.48 and Theorems 1.46 and 1.47. Lemma 1.44 is a statement about the solution of the adjoint equation and cannot be stated without it, and Theorem 1.46 has the conclusion of Theorem 1.42, so a proof by the maximum principle alone would formalize neither. Theorems 1.47 and 1.48 need solutions in `C⁴`, which the estimates of stage 2 don't reach without the Hölder theory of alternative 2 in section 14. `v0.1` lists the section as a known limit. Stage 6 of section 14 is that work.
- **The viscous part of Chapter 1 in `v0.1` is therefore** Theorem 1.25, Theorem 1.13 with nothing assumed about the viscous solutions, Corollary 1.28 and Theorem 1.42.

The chain, with the sizes estimated on 7 December (not yet drafted as packets, except where a task is named):

| Stage | Content | Size |
|---|---|---|
| 2 | `TRAN-VISCOUS-HJ-LOCAL-EXISTENCE`, then the same with `λ u` | In progress |
| 3 | Regularity for positive time (third derivatives in `x`), a bound for `D²u` from a bound for `Du`, continuation: `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`, to be split | One large packet, three small or medium |
| 4 | Theorem 1.25 for `ε < 1/n`, global existence, Theorem 1.13 with no hypothesis: `TRAN-BERNSTEIN-CAUCHY`, to be split; and the bound with `λ > 0` | Three medium |
| 5 | The static equation: the a priori gradient bound, existence as the limit `t → ∞`, Corollary 1.28, the doubling argument of Theorem 1.42 | One large, four small or medium |

Three pieces need nothing from stage 2 and can be proved beside it: a Gronwall inequality with a weakly singular kernel, the static a priori gradient bound, and the doubling argument of Theorem 1.42 for solutions with a given gradient bound. The results of stage 1 are on `main` with no notes or challenges, which they need before the chapter can be audited.

## 17. Towards 15 December: as much of the book as can be approved (11 December 2026)

A survey of 11 December (107 of the 213 targets proved on `main`, notes for 26 of them, all in Chapter 1) showed that the book's results are held back by notes and audits more than by proofs. The owner decided the same day:

- **Any Tran chapter fully approved on 15 December joins `v0.1`, not only Chapter 1.** A chapter joins only if every note it has is approved, none stale, no objection open; `docs/release/scope.toml` changes that day. What is not finished ships as work in progress.
- **Antigravity audits first through 15 December.** Its standing audit prompt comes before its coding prompt. The Tran proof packets are reassigned to Claude workers (Sonnet where possible): `TRAN-DISCOUNTED-UNIQUE`, `TRAN-DISCOUNTED-CELL-ESTIMATES`, `TRAN-HBAR-FLAT-PARTS`, `TRAN-ALMOST-PERIODIC-CELL`, `TRAN-HOMOGENIZATION-EXISTENCE`.
- **The library form for `v0.1`.** Tran's results stay in the library chapters, with library challenges. The standalone package of `BOOK_PACKAGES.md` (D2 to D5: `Books.Tran2021`, a standalone challenge per chapter, Part IV of the book of results) waits for `v0.2`.
- **Theorem 3.14 (the Hopf formula) is recorded as a finding,** `TRAN-THM-3-14-BOUNDED-CONVEX` in `paper_registry/Tran2021.toml`: under the printed hypotheses a bounded convex `u₀` is constant. A packet for the formula with convex Lipschitz data that isn't bounded needs unbounded solutions, their comparison principle and game representation, and waits for `v0.2`.

The work, in order: notes and challenges for Chapter 1's viscous results (by 12 December), Chapter 2 reconciled from its two branches, Chapter 3's objections answered, Chapter 4's notes rebuilt from `statements/tran-ch4`, notes for Appendices C, D, E and F, and for the proved items of Chapters 5 to 7. Each branch is audited by Codex and by Antigravity where Antigravity is not an author. The last notes are written by 13 December, so that two rounds of objections fit before the 15th. Chapters 6 to 8 beyond what is proved, the nonconvex one-well results and the weak KAM bridge are `v0.2`.

## 18. All of the book in `v0.1` (13 December 2026)

The owner decided on 13 December 2026 that all of the book joins `v0.1`, replacing the deferrals of section 17: every result the inventory does not mark `expository`, `mathlib` or `tauceti` is stated, with a challenge target and an approved note, by the 20 December freeze, and what is not proved by then ships as an open target. The decisions of section 17 on the library form and on Theorem 3.14 stand.

A survey of 13 December, matching the inventory's numbers against the citations in the Lean and the notes, found about 60 results not yet stated anywhere: Theorems 1.16, 1.47 and Lemma 1.48; Section 2.7 (2.47 to 2.54); 4.33 to 4.37 and 4.40; 5.15 to 5.21; 6.17 to 6.26; 29 items of Chapter 7 from Theorem 7.5 on; E.3, E.5, G.1 and G.2. The work:

- `statements/tran-ch1-2-e`: Chapters 1 and 2 and Appendix E.
- `statements/tran-ch4-6-g`: Chapters 4, 5 and 6 and Appendix G. Where a claimed packet (`TRAN-NONCONVEX-ONE-WELL`, `TRAN-HBAR-LAGRANGIAN-AVERAGE`) already plans a result, its challenge uses the packet's names, so the packet proves it against that target.
- Chapter 7 after `docs/tran-ch7-notes` lands, since that branch moves the definitions it builds on into `Spec/`. Its new definitions (closed and invariant measures, Mather measures and sets, the function S(x, y), the projected Aubry set) go to the owner before their notes are audited.
- Appendices C to F from `docs/tran-appendix-notes`, merged with `main` and audited.

Each branch is audited by Codex, and by Antigravity where Antigravity is not an author.
