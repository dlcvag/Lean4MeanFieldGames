# Fidelity comparison by codex

## Source reconstruction (written before opening Lean or the challenge)

Source: `literature/books/foundations/Brezis2011.pdf`, bibliography key
`brezisFunctionalAnalysisSobolev2010`. The PDF was read from the main checkout's
literature collection because this worktree has no literature directory.
Section 7.1, printed pp. 181–183, assumes throughout a Hilbert space H.
Section 5.1, pp. 131–132, defines this as a real inner-product space complete
in its induced norm. Section 2.6 defines an unbounded linear operator as a
linear map on a linear subspace D(A), with no prior density, closedness or
boundedness requirement. Closed means closed graph in H × H.
For every such A, monotonicity means (Av,v) ≥ 0 for every v in D(A).
Maximal monotonicity means this plus: for every f in H there exists u in D(A)
with u + Au = f. It is not an assumption of surjectivity at every positive scale.

The definition on p. 182 sets Jλ = (I + λA)⁻¹ and Aλ = (I − Jλ)/λ
for every λ > 0. Proposition 7.2, pp. 182–183, asserts:
(a1) Aλv = A(Jλv) for every v in H and λ > 0;
(a2) Aλv = Jλ(Av) for every v in D(A) and λ > 0;
(b) |Aλv| ≤ |Av| for every v in D(A) and λ > 0;
(c) Jλv → v for every v in H as λ decreases to 0;
(d) Aλv → Av for every v in D(A) as λ decreases to 0;
(e) (Aλv,v) ≥ 0 for every v in H and λ > 0;
(f) |Aλv| ≤ |v|/λ for every v in H and λ > 0.
These are strong pointwise limits, not operator-norm limits. Their convergence
rates may depend on A and v. Bound (b) has constant 1 and (f) has precisely
1/λ, with no dependence on v or A in that coefficient. The entire proposition
uses the same A and the same uniquely defined resolvents. Page 183 was also
rendered and visually checked, including the quantifiers and formulas.

## Binder and hypothesis classification

The project introduces four definitions, all in
`lean/AnalysisBase/Spec/Monotone/Linear.lean:34`–76, and no additional structure.
The two conjuncts of maximal monotonicity are expanded below rather than
being accepted as an opaque bundle. The upstream operator's fields are also
listed. Rows for definition parameters apply at each occurrence.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of H | typing |
| H, the arbitrary ambient Hilbert space | standing |
| NormedAddCommGroup H | standing |
| InnerProductSpace ℝ H, with its compatible real norm | standing |
| CompleteSpace H | standing |
| A : LinearPMap ℝ H H | source |
| A.domain : Submodule ℝ H | source |
| Domain carrier, zero membership, closure under addition, closure under real scalar multiplication | source |
| A.toFun : A.domain →ₗ[ℝ] H | source |
| A.toFun underlying function | source |
| A.toFun preservation of addition | source |
| A.toFun preservation of scalar multiplication | source |
| hA : IsMaximalMonotoneLinear A | source |
| hA.1 : IsMonotoneLinear A | source |
| v : A.domain in IsMonotoneLinear | source |
| 0 ≤ inner ℝ (A v) v for every such v | source |
| hA.2 : surjectivity of I + A | source |
| f : H universally quantified in hA.2 | source |
| u : A.domain existentially quantified in hA.2 | source |
| u + A u = f in hA.2 | source |
| H and its norm and inner product in each Spec definition | standing |
| A parameter in each Spec definition | source |
| lam : ℝ in the resolvent definition, evaluated at positive scales here | source |
| 0 < lam in the resolvent branch condition (not an additional theorem premise) | source |
| J : H →L[ℝ] H existential in the resolvent branch | source |
| Linearity and continuity bundled into J | source |
| u : A.domain in J's left inverse condition | source |
| J (u + lam • A u) = u in that condition | source |
| f : H in J's right inverse condition | source |
| u : A.domain existential in J's right inverse condition | source |
| J f = u and u + lam • A u = f in that condition | source |
| h, the proof of the resolvent branch condition used for choose | typing |
| lam : ℝ in the Yosida definition, evaluated at positive scales or in the right-hand limit | source |
| v : H in clause (1) | source |
| lam : ℝ in clause (1) | source |
| 0 < lam in clause (1) | source |
| hv : Jλ v ∈ A.domain, existential conclusion in clause (1) | source |
| v : A.domain in clause (2) | source |
| lam : ℝ in clause (2) | source |
| 0 < lam in clause (2) | source |
| v : A.domain in clause (3) | source |
| lam : ℝ in clause (3) | source |
| 0 < lam in clause (3) | source |
| v : H in clause (4) | source |
| lam : ℝ in the function under the limit in clause (4) | source |
| v : A.domain in clause (5) | source |
| lam : ℝ in the function under the limit in clause (5) | source |
| v : H in clause (6) | source |
| lam : ℝ in clause (6) | source |
| 0 < lam in clause (6) | source |
| v : H in clause (7) | source |
| lam : ℝ in clause (7) | source |
| 0 < lam in clause (7) | source |

## Source against note, and note against Lean

Verdict: PASS

The seven numbered Statement clauses correspond exactly to Brezis 7.2
(a1), (a2), (b), (c), (d), (e), (f). Explicit membership Jλv ∈ D(A) in
clause (1) supplies the typing fact implicit in the source's A(Jλv).
There is no restriction to bounded A or finite-dimensional H. The production
signature at `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:288`
agrees byte for byte with its challenge signature at
`Challenges/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:54` (excluding proof).
Every domain quantifier, bound and limit matches the note and source.
The filters `𝓝[>] 0` are the correct positive-parameter limits, and the target
neighborhoods are the norm topology of H. Neither limit claims operator-norm
convergence. This is the complete proposition rather than a weak replacement.

The only explicit witness, hv, depends on A, λ and v, and certifies domain
membership; proof irrelevance makes the resulting A application independent
of its proof. Jλ and Aλ depend only on A and λ. Bound (3) has constant 1;
bound (7) has coefficient exactly 1/λ, universally in A and v. Neighborhood
thresholds in (4) and (5) may depend on A, v and the error tolerance, as in the
source. No uniform convergence rate has slipped into or out of the signature.
The motivational phrase “uniformly controlled” is read with the explicit
bounds: it does not mean that the operator norms of Aλ stay bounded as λ → 0.

## Definitions and choice checks

- **Monotonicity:** body PASS, carrier PASS, representative independence PASS,
  characterization PASS, choice independence PASS. It is precisely the source's
  quadratic-form inequality on the domain. For linear operators it also gives
  the difference-pair formulation by applying it to u − v.
- **Maximal monotonicity:** body PASS, carrier PASS, representative independence
  PASS, characterization PASS, choice independence PASS. The definition at
  `lean/AnalysisBase/Spec/Monotone/Linear.lean:44` adds only surjectivity at 1.
  It does not assume density, closedness or the requested positive-scale results.
- **Resolvent:** body PASS on the stated positive maximal-monotone regime;
  carrier PASS (a continuous linear H → H map, with image in D(A)); representative
  independence PASS; characterization PASS; arbitrary-choice independence PASS
  on that regime. The branch at line 57 requires both inverse equations.
  If J and K satisfy them, write f = u + λAu using K's right inverse equation;
  Jf = u = Kf by J's left inverse equation. Thus `Classical.choose` selects a
  unique map. Its existence is a consequence, not an extra hypothesis.
  Monotonicity gives ||u|| ≤ ||u + λAu||. Starting with surjectivity at 1,
  the contraction u ↦ Jλ₀((λ₀/λ)f + (1 − λ₀/λ)u) proves surjectivity
  for λ > λ₀/2; iteration reaches every positive λ. The inverse is linear
  and contractive. The source proof and the helper at
  `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:182` both establish
  that the zero fallback is unreachable here. Outside this regime the
  definition is a documented totalization, not a mathematical inverse claim.
- **Domain and graph:** PASS. Upstream `LinearPMap` has exactly a submodule
  and a linear map on it (`mathlib/Mathlib/LinearAlgebra/LinearPMap.lean:41`).
  There is no implicit continuity, density or closedness field. Its graph
  consists of (u,Au) with u in its domain (line 791), and `IsClosed` means
  closedness of that graph in the product topology
  (`mathlib/Mathlib/Topology/Algebra/Module/LinearPMap.lean:59`). Subtype
  membership proofs do not change the vector or the application of A.

## Mechanical and scope checks

`mfg.py coherence` was run without writing. It printed no statement-specific
warning and no argument-free Prop warning. It exited 1 because
`docs/ledger.csv` is out of date, and reported 426 upstream declarations without
notes globally. Those are not evidence against these mathematical statements;
the ledger was deliberately not rewritten. Independently inspecting the local
closure shows that the only Prop definitions, IsMonotoneLinear and
IsMaximalMonotoneLinear, both take A and expand to the source hypotheses.
No hidden fixed proposition is assumed. This is a source/statement audit,
not a new build, kernel replay, or status certification.

The bibliography entry at `bibliography/mfgv10_nn.bib:2654` gives year 2011
and the correct book despite the key's suffix 2010. No source misprint affecting
these propositions was found. No other auditor's comparison was read.
The compact-support, L-infinity duality, L-one weak-compactness and
vector-valued integration traps do not occur: there are no integrals,
derivatives or dual identifications, and the vector setting is explicitly a
complete real inner-product space. No finite-dimensionality, separability or
boundedness of A is assumed. The zero-dimensional Hilbert space is legitimate.

## Yosida definition, vacuity, and independent check

For `yosidaApprox` at `lean/AnalysisBase/Spec/Monotone/Linear.lean:74`:
body PASS (λ⁻¹ • (I − Jλ)); carrier PASS (bounded linear H → H for each
positive λ); representative independence PASS (no quotient representatives);
characterization PASS (exactly the source formula); choice independence PASS
(inherited from the unique resolvent). There is no additional project bundle.
At λ = 0 the definition is zero, but no pointwise claim evaluates that case.
The right-neighborhood filter is nontrivial: every interval (0,ε), ε > 0,
is nonempty and it excludes zero. Thus zero totalization cannot prove either
limit. The positive-scale resolvent branch was justified above, so positivity
alone is not being mistakenly treated as proof that the branch is selected.

Nonvacuity: H = ℝ, D(A) = H, A = 0 satisfies the premises, with Jλ = I and
Aλ = 0; A = I gives Jλ = I/(1+λ) and Aλ = I/(1+λ), verifying nonzero examples
of all seven clauses and both limits. These are mathematical witnesses, not
newly compiled Lean tests. No division-by-zero case is used.

Independent proof check: write v = Jλv + λA(Jλv) to obtain (1). For v in D(A),
linearity applied to (v − Jλv)/λ yields (I + λA)Aλv = Av, proving (2).
Contractivity gives (3). On D(A), ||Jλv − v|| ≤ λ||Av||; density and the
uniform bound ||Jλ|| ≤ 1 extend (4) to H. Applying (4) to Av and using (2)
gives (5). Finally
(Aλv,v) = λ||Aλv||² + (A(Jλv),Jλv) ≥ λ||Aλv||².
This proves (6), and Cauchy–Schwarz proves (7), with the zero Aλv case handled
separately. The production proof also uses this stronger inequality.
The note's brief alternative suggestion that (7) follows merely from (6)
and resolvent contractivity would be insufficient alone; the displayed
stronger identity supplies the needed argument and the audited statement is
correct. No additional premise or weak target conceals this step.

Validation: `mfg.py audit-form` passed for this comparison.
