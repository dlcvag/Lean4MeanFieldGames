# TORUS-CUBE-BRIDGE report

Date: 11 November 2026. Branch: `work/TORUS-CUBE-BRIDGE`.

## Implementation

All six requested groups of results are implemented. The two library modules contain one
new definition, eighteen public theorems, and three private measure-transfer helpers.
No library module imports a paper. No challenge, specification, interface, note, dependency,
or existing theorem statement was changed.

`AnalysisBase.Domains.cubeToTorus` is the sole proposed definition. It evaluates a function
on `Fin d → ℝ` at `WithLp.ofLp (torusSection d x)`. The existing section chooses `(0,1]^d`;
the proofs identify its restricted volume with the requested literal `[0,1)^d` measure.
An inverse definition is unnecessary: quotient pullback is written with the existing
`torusQuotient` and `WithLp.toLp`.

The proposal in `docs/proposals/TORUS-CUBE-BRIDGE.md` gives a proposed note name, readable
statement, and exact Lean signature for every public result, and the definition's body.
The definition and public statements still await the normal owner approval and statement
review process. This packet provides the implementation, without creating notes or challenges.

| Request | Proved declarations |
| --- | --- |
| Norms and measure | `cubeToTorus_eLpNorm`, `cubeToTorus_memLp_iff`, `cubeToTorus_aestronglyMeasurable_iff`, `cubeToTorus_integrable_iff`, `cubeToTorus_integral`, `cubeToTorus_ae_eq_iff` |
| Arbitrary a.e. conditions | `cubeToTorus_ae_iff` |
| Pointwise operations | `cubeToTorus_comp`, `cubeToTorus_mul` |
| Round trips | `cubeToTorus_quotient`, `cubeToTorus_lift` |
| Smooth tests | `exists_smoothPeriodic_of_cube`, `SmoothPeriodic.cube_smooth`, `SmoothPeriodic.cube_periodic`, `SmoothPeriodic.cube_partialDeriv` |
| Weak derivatives | `hasWeakDeriv_cubeToTorus_iff` |
| Cube to Sobolev | `exists_w1p_of_cube` |
| Sobolev to cube | `exists_periodic_cube_representatives` |

The first fifteen theorems are in `lean/AnalysisBase/Domains/CubeTorus.lean`, namespace
`AnalysisBase.Domains`. The final three are in `lean/AnalysisBase/Sobolev/TorusCube.lean`,
namespace `AnalysisBase.Sobolev.Torus`.

## Hypotheses and mathematical fidelity

No periodicity of the input functions is needed for norms, measurability, integrability,
integrals, a.e. equality or predicates, composition, multiplication, the torus round trip,
weak-derivative equivalence, or the cube-to-Sobolev construction. Their statements depend
only on the functions' a.e. classes on the cube. In particular, neither `u` nor `Du` needs
to be globally periodic for `exists_w1p_of_cube`.

Periodicity is required for `cubeToTorus_lift`, which recovers a coordinate function at
every point of all coordinate space. The cube-to-test theorem assumes the literal integer
periodicity of the test; the converse tests use the periodicity built into `SmoothPeriodic`.
The Sobolev-to-cube theorem *produces* globally measurable and integer-periodic scalar `u`
and vector `Du`, without assuming periodic input representatives.

The weak-derivative equivalence retains the separate `Integrable f` hypothesis. The cube
predicate itself is exactly `MemLp g 1` and integration by parts against all functions with
`ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)` and the specified integer periodicity. Its derivative is
exactly `fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)`. Smoothness makes these genuine classical
derivatives. The equivalence does not silently strengthen the cube predicate by adding
integrability of `f` inside it.

For Sobolev construction, `MemLp u p` and `1 ≤ p` imply the needed integrability because the
cube and torus have finite measure. The norm and `MemLp` bridges allow every extended
exponent, including zero and infinity; Sobolev results include both `p = 1` and `p = ∞`.
Every result allows `d = 0`.

The norm identities keep the codomain norm unchanged. In particular, they do not assert
an isometry between supremum-norm coordinate space and Euclidean space; smoothness and
coordinate derivatives transfer through their existing continuous linear equivalence.

The integral identity deliberately includes Mathlib's totalized integrals. Applications
that need actual integrability use `cubeToTorus_integrable_iff`; the weak derivative
equivalence explicitly supplies the integrability required by the library relation.
No mathematical statement was found false, weakened, or left unproved. The different
half-open seams do not give pointwise agreement for arbitrary nonperiodic functions;
the corresponding all-space identity therefore has a periodicity hypothesis.

## How a paper uses the bridge

1. Unpack the paper's standalone cube Sobolev predicate into `MemLp u p`, the coordinate
   `MemLp` conditions for `Du`, and the literal weak test equations. Quantification over
   the paper's bundled tests is equivalent to quantification over the underlying function
   with its two proof fields. Apply `exists_w1p_of_cube` to obtain `U : W1p d p` whose
   value and each gradient coordinate represent the transfers of `u` and `Du`.
2. Transfer a density `m` separately with `cubeToTorus`. Its `MemLp` condition transfers
   with `cubeToTorus_memLp_iff`; nonnegativity, positivity, and other a.e. restrictions
   transfer with `cubeToTorus_ae_iff`.
3. Transfer integrands built from `u`, `Du`, `m`, and coefficients by composition and
   multiplication. For an integrand depending on several fields, view those fields as
   one tuple-valued function; evaluation through the section commutes definitionally with
   tuple formation and coordinate projection. Transfer any spatial coefficient at the
   same section as well. Use `cubeToTorus_integrable_iff` for integrability and
   `cubeToTorus_integral` for the equation or inequality of integrals. Arbitrary a.e.
   constraints can likewise be expressed as predicates on tuple-valued data.
4. Use `exists_smoothPeriodic_of_cube` and the three converse test theorems to convert
   the test class and its exact coordinate derivatives. The weak derivative equations
   are precisely `hasWeakDeriv_cubeToTorus_iff`, so library Sobolev theorems apply to `U`.
5. After applying torus theorems, use `exists_periodic_cube_representatives` to return
   measurable, periodic `u` and `Du` satisfying all cube Sobolev conditions. For a density
   represented by a torus `Lp` element, compose its measurable representative with
   `fun x => torusQuotient d (WithLp.toLp 2 x)`. `cubeToTorus_quotient` recovers the torus
   representative exactly; the measure theorems transfer its properties back. Use
   `cubeToTorus_ae_eq_iff` when comparing with prior cube representatives.

This usage requires only a small equivalence proof inside the paper between its own
standalone definitions and the literal hypotheses of these library theorems. The library
itself has no dependency on the paper or its names.

## Validation

- `lake build AnalysisBase.Domains.CubeTorus AnalysisBase.Sobolev.TorusCube check_axioms`:
  passed.
- `lake exe check_axioms AnalysisBase.Domains.CubeTorus`: passed, 112 declarations.
- `lake exe check_axioms AnalysisBase.Sobolev.TorusCube`: passed, 386 declarations.
- All eighteen public signatures match the proposal verbatim, and both Lean files are
  below 1,000 lines with every line at most 100 columns.
- A separate agent reviewed the statements against all six task requirements and found
  no missing cases or extra mathematical assumptions. This is an internal review, not a
  recorded cross-family fidelity audit.
- Full `python3 tools/mfg.py check`: **passed, exit 0**, in the temporary validation clone
  `/private/tmp/torus-cube-bridge-check-56fb6t65`. The two new Lean sources were verified
  byte-for-byte identical to those in the delegated clone. Results:
  - Kernel replay: 2,999 declarations in 110 modules, passed.
  - Whole-project axiom check: 2,999 declarations, passed.
  - All 54 recorded challenge/refutation comparisons passed.
  - Coherence: 246 notes, zero problems.
  - Both book PDFs generated successfully. The checker also reported the existing
    nonblocking upstream-note coverage backlog (184 declarations).
  The full log is `/tmp/torus-cube-bridge-mfg-check.log`. This command regenerates notes,
  ledger, and book files, so it was isolated to preserve the four-file edit restriction
  in the delegated clone. The validation clone shares only the read-only pinned dependency
  store and has its own copied build artifacts.

## Remaining work and delivery

No requested mathematical result remains unproved. Subsequent note/challenge creation,
definition approval, and formal statement audits are outside this packet's scope.
The files are **uncommitted**. The authorized staging attempt failed because the sandbox
could not create `.git/index.lock` (`Operation not permitted`); no commit was possible.
The intended commit is `feat(domains): bridge cube and torus Sobolev functions`, with the
trailer `Agent: codex`. A person can use the existing `commit-worker TORUS-CUBE-BRIDGE`
workflow outside this sandbox. Nothing was pushed or landed on `main`.
