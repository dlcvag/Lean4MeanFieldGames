# Fidelity audit: FGU-Partial-Derivative

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

Section 2 notation (line 367), and the weak test functions in the solution definitions: scalar functions are on T^d, their gradients take values in R^d, and D is the Sobolev derivative. For smooth periodic tests this agrees with the ordinary coordinate partial derivatives. No formula may silently replace a nonexistent classical derivative with zero. Classical smoothness eliminates that issue for tests; a type of arbitrary gradient fields need not assert that each field is an actual gradient.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Gradient: d : ℕ | standing | Finite torus dimension |
| gradient: implicit d : ℕ | standing | Same finite dimension |
| φ : SmoothPeriodic d | source | Smooth periodic scalar test |
| SmoothPeriodic.toFun : Field d | typing | Underlying scalar function of the test bundle |
| SmoothPeriodic.smooth : ContDiff ℝ infinity toFun | source | Smooth test class of the paper |
| SmoothPeriodic.periodic : IsPeriodic toFun | standing | Lift of a torus test |
| IsPeriodic: k : Fin d → ℤ | typing | Lattice translations |
| IsPeriodic: x : Point d | typing | All points for periodicity |
| x : Point d in gradient | source | Point of evaluation |
| i : Fin d in gradient | typing | Requested coordinate of the vector |

Verdict: PASS

The note's formula agrees with `fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)`. The upstream `Pi.basisFun_apply` theorem in Mathlib's `LinearAlgebra/StdBasis.lean` identifies that vector with `Pi.single i 1`, so it is exactly the i-th coordinate partial derivative. Finite-dimensional equivalence of the Pi and Euclidean norms preserves the Fréchet derivative; using the sup norm does not change coordinate gradients or dot products.

Definition verdicts:
- Body: PASS for both names. `Gradient d` abbreviates the ambient type of vector fields, and the actual gradient function evaluates the classical derivative on every standard basis vector.
- Carrier/type: PASS. The ambient type Point d→Point d intentionally contains all vector fields; it is not a subtype certifying exact gradients. The actual operator takes the SmoothPeriodic bundle, whose three fields are expanded in the table. The note uses “gradient field” as the name of this ambient type and explicitly defines it as any such function; mathematical exactness is imposed by the derivative or separate Sobolev predicate.
- Representatives: PASS. Smooth tests are bare functions, not Lp classes. If two periodic smooth functions agree a.e. on the cube, continuity and periodicity make them equal everywhere; their derivatives then agree. The computed gradient is also periodic, by differentiating φ(x+k)=φ(x).
- Characterization: PASS. Smoothness makes the actual Fréchet derivative exist everywhere, and its values on the basis determine the derivative. Thus the formula gives the full ordinary gradient, not an arbitrary compatible vector.
- Arbitrary choice: PASS. `fderiv` has a zero fallback outside differentiability, but every bundled input is C-infinity, hence differentiable at every x. Neither a chosen representative nor a junk derivative is used.

Constants give gradient zero. In positive dimension φ(x)=sin(2π x_i) has the expected nonzero cosine derivative in coordinate i, so this is not a vacuous zero operator. For d=0 the empty gradient is correct. No unsupported completeness, weak L1 convergence or scalar-duality claim appears.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
