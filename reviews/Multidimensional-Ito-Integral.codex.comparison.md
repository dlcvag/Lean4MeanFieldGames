# Fidelity comparison: Multidimensional-Ito-Integral

Auditor: codex. Date: 2026-12-19. No challenge is assigned.

## Source premises reconstructed before opening the note or Lean

The source is Øksendal, *Stochastic Differential Equations*, sixth edition,
`MR2001996`, checked in `literature/books/foundations/Oksendal2003.pdf`.
Section 2.1, pp. 8–10, assumes a complete probability space
(Ω, F, P); random variables are measurable and Lp identifies a.e. equal
representatives. Time is nonnegative, and values are finite-dimensional real
vectors. These are source conventions, not hypotheses inferred from Lean.

Section 3.3, pp. 34–35, Definition 3.3.1: let B=(B₁,…,B_n) be an
n-dimensional Brownian motion. Fix 0 ≤ S < T and an increasing filtration
H for which every B_j is a martingale. For every m×n matrix of real
processes v=(v_ij), require each entry to be jointly measurable,
H-adapted and of finite expected square energy on [S,T]. The integral
is the m-vector with i-th entry Σ_(j=1)^n ∫_S^T v_ij dB_j. Each scalar
integral must allow dependence on the common filtration, not just the
natural filtration of its own coordinate; ∫B₂ dB₁ is an explicit example.
The source includes the common natural filtration as a special case and
also larger compatible H. The finite vector sum is well defined modulo
P-null sets and depends on every corresponding coefficient and coordinate.

## Verdict and comparison

Verdict: PASS

`lean/AnalysisBase/Spec/Stochastic/ItoIntegralMultidim.lean:39` defines
exactly the row-by-coordinate sum in Definition 3.3.1, p. 34. Its i-th
output is `∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v i j)`.
The common filtration is passed to every scalar integral; it is not
replaced by the natural filtration of a single coordinate. The coefficient
is v_ij, not v_ji, and the integrator is B_j, not B_i. All dimensions are finite.

The note's unrestricted formula is explicitly a composition of the already
totalized scalar operation, not a claim that every arbitrary integrator and
matrix has a classical stochastic integral. Its Behaviour specifies the
Brownian/V hypotheses under which the terms have the source's meaning.
The local definition and its source-domain interpretation pass. This does
**not** approve the separate unrestricted product-carrier claims in the
`Ito-Integral` note, which have their own failing comparison. On the source's
probability domain the problematic non-s-finite carrier branch is unreachable.

## Binder and dependency-field inventory

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type u` | standing | Sample space. |
| Universe `u` | typing | Size parameter only. |
| `{mΩ : MeasurableSpace Ω}` | standing | Ambient sigma-algebra. |
| `ℱ : Filtration NNReal mΩ` | source | Common filtration of the integrator and integrands. |
| `ℱ.seq` | source | Sigma-algebra at every time. |
| `ℱ.mono'` | source | Increasing with time. |
| `ℱ.le'` | standing | Contained in the ambient sigma-algebra. |
| `P : Measure Ω` | source | Source P is a probability; the definitions themselves take a measure. |
| `S : NNReal` | source | Initial time. |
| `T : NNReal` | source | Finite terminal time. |
| `S ≤ T` in prose, not a Lean argument | ruled (plan.md section 14) | Equality gives zero energy and zero integral. |
| `m : ℕ` | source | Number of output rows. |
| `n : ℕ` | source | Number of Brownian coordinates. |
| `B : NNReal → Ω → EuclideanSpace ℝ (Fin n)` | source | Vector-valued integrator. |
| `v : Fin m → Fin n → NNReal → Ω → ℝ` | source | All entries of the matrix integrand. |
| Row index `i : Fin m` | source | Every output component. |
| Summation index `j : Fin n` | source | Every corresponding Brownian coordinate. |
| Evaluation `t : NNReal`, `ω : Ω` in B_j | source | Same time and outcome for each coordinate. |
| Scalar process argument `v i j` in `itoIntegral` | source | Correct entry for row i, integrator j. |
| Scalar `MemLp` test in `itoIntegral` | typing | Explicit totalization; guaranteed on the source V-domain. |
| Scalar class membership in `elementaryClosure` | typing | Extension domain; density guarantees it for the source V-domain. |
| Input class and closure-membership proof of `itoIntegralCLM` | typing | Subtype expressing that extension domain. |
| Scalar extension bound `∃ C, ∀ φ, norm(I φ) ≤ C * norm(E φ)` | typing | Internal criterion; C=1 for every Brownian coordinate in the common filtration. |
| Generator-process `MemLp` test in `toLp` | typing | Bounded coefficients on the source probability space make this true. |
| Formal combination `φ : ElementaryGen ℱ S T →₀ ℝ` | typing | Finite source step sum. |
| `g : ElementaryGen ℱ S T` | typing | Generator bundle in the dependency; all fields follow. |
| `g.a : NNReal` | source | Left endpoint. |
| `g.b : NNReal` | source | Right endpoint. |
| `g.e : Ω → ℝ` | source | Coefficient. |
| `g.le_a : S ≤ a` | source | Cell starts in the integration interval. |
| `g.a_le_b : a ≤ b` | source | Ordered cell. |
| `g.b_le : b ≤ T` | source | Cell ends in the integration interval. |
| `g.measurable_e : Measurable[ℱ a] e` | source | Left-endpoint measurability. |
| `g.bounded_e : ∃ C, ∀ ω, abs (e ω) ≤ C` | ruled (plan.md section 7, restricted statements) | The linked generator Statement names boundedness; truncation preserves the required approximation domain. |
| Bound `C : ℝ` in `bounded_e` | source | Each coefficient has its own pointwise bound. |
| Sample binder `ω : Ω` in `bounded_e` | source | The bound holds for every sample. |
| Time/sample evaluation `t : NNReal`, `ω : Ω` | source | Generator process is e times the Ico a b indicator. |
| Finite-sum generator and coefficient binders `g`, `c : ℝ` | typing | Finite presentation, not an additional integrability premise. |
| Generator-integral `MemLp (e * (B_b - B_a)) 2 P` branch | typing | Canonical L² class when available, otherwise zero. |
| `timeVolume S T` | source | Restricted Lebesgue measure on NNReal, with no free field or chosen weight. |
| `IsFilteredPreBrownianReal.toIsPreBrownianReal` (Behaviour domain) | source | Each centered scalar coordinate has the Brownian finite-dimensional laws. |
| Inherited `IsPreBrownianReal.hasLaw`, every finite set of times | source | Exact joint Gaussian laws. |
| `HasLaw.aemeasurable` | typing | Law representation; adaptedness below gives actual coordinate measurability. |
| `HasLaw.map_eq` | source | Correct Gaussian distribution. |
| `IsFilteredPreBrownianReal.adapted` | source | Coordinate B_j is adapted to the common filtration. |
| `IsFilteredPreBrownianReal.indep_sub` | source | Increment is independent of the past; follows in the usual source continuous Brownian/martingale setting. |
| Increment start s : NNReal | source | Every initial time. |
| Increment end t : NNReal | source | Every terminal time. |
| Increment order s≤t | source | Future increment relative to the past at s. |
| `itoClass` input class F (Behaviour domain) | source | Square-integrable entry class. |
| `itoClass` existential representative f | source | A process representing that entry. |
| `itoClass`: joint measurability of f | source | Condition (i). |
| `itoClass`: adaptation of f, for every time | source | Condition (ii). |
| `itoClass`: a.e. agreement of F and f | typing | Quotient representation of condition (iii). |
| `itoClass.zero_mem'` | typing | Proved zero-membership obligation. |
| `itoClass.add_mem'` | typing | Proved addition-closure obligation. |
| `itoClass.smul_mem'` | typing | Proved scalar-closure obligation. |

## Separate definition checks

- **Body: PASS.** The finite sum is exactly the printed formula, component
  by component, without a transpose, omitted column or extra covariance factor.
- **Carrier/type: PASS.** `Fin m → Lp ℝ 2 P` is the vector of scalar L²
  classes described in the note. For finite m this is canonically the same
  collection of random vectors modulo a common P-null set as vector-valued L².
  The definition does not assert an equality between a sup norm on a Pi type
  and the Euclidean vector norm. No such equality is needed to form the sum.
- **Representative independence: PASS.** Scalar integrals are L² classes;
  addition and finite sums are quotient operations. Changing representatives
  changes at most a finite union of null sets. On the source domain the
  scalar isometry and density give invariance under changes of entry
  representatives in time-product L² as well.
- **Characterization: PASS on exactly the source domain specified by the note.**
  B_j is a Brownian martingale for the shared filtration and v_ij is an
  admissible scalar integrand, so every summand is the source scalar integral.
  The finite collection of these values is Definition 3.3.1 itself, not just
  an operation compatible with one of its consequences.
- **Arbitrary choice/junk: PASS.** This wrapper introduces no choice or
  fallback. It inherits the explicitly totalized scalar integral outside
  its admissible domain. On a probability space with admissible entries,
  scalar isometry and density prevent each scalar zero fallback from firing.

For clarity, the filtered source condition can be read as a martingale
condition in Section 3.3. Brownian sample paths are continuous and have
quadratic variation t, independently of filtration. The exponential
martingale then has the conditional Gaussian characteristic function,
so each future scalar increment is independent of the past sigma-algebra.
Thus the filtered Brownian condition used for the scalar construction
covers the source's usual larger compatible filtrations, not merely the
natural filtration of each coordinate. In particular v_11=B₂ can be
integrated against B₁ using the common two-coordinate filtration.

For a concrete nonvacuity check take a constant deterministic matrix A and
v_ij(t,ω)=A_ij on [S,T]. The result is A(B_T−B_S), a nonzero Gaussian
vector whenever A is nonzero and S<T. With A=I and m=n this recovers the
Brownian increment itself. Shifting B by a fixed starting vector x cancels
in every elementary increment and therefore in the scalar extension.
The n=0 sum is zero, m=0 is the unique empty vector, and S=T gives zero.
These are the harmless finite-dimensional/zero-interval extensions under
plan.md section 14; their validity follows directly from empty sums and
zero increments. Finite sums of L² variables are again L² by the triangle
inequality, so there is no missing vector-target integrability assumption.

No new constants or witnesses occur in the wrapper; scalar choices are
unique in L² and cannot alter the output. The elementary boundedness
restriction is sound on the source domain by truncation, and finite
presentations refine to ordinary partitions. The known compact-support,
L∞-duality and weak-L1-compactness traps are irrelevant. This is the complete
matrix definition, not a weaker theorem offered in place of it.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warnings and no zero-argument Prop warnings for these declarations. Its two
failures were the unrelated stale built book and status editions. It also
reported the global advisory that 430 upstream declarations have no note;
that advisory did not identify a defect in these audited definitions.
No fixed unproved Prop premise was found in the inspected definition bodies.

This is a fidelity audit of the listed definitions, constructors and projections,
not a kernel replay or a certification of the proof-status claims in linked
Behaviour sections. No build was run. Source premises were written above before
opening this note or its Lean; no other system's comparison or audit fixture was
read. `docs/SPEC_CHANGES.md` records the additions but explicitly says it records
no approval, so it was not treated as an owner's approval of a generalization.
The form was checked with `mfg.py audit-form`.
