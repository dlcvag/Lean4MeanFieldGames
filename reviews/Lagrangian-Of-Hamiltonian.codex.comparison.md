# Codex fidelity comparison

## Source premises reconstructed before opening the note or Lean

The source is Tran, *Hamilton--Jacobi Equations: Theory and Applications* (2021),
`literature/books/Tran2021/chapter2-HJ.tex`, section “Legendre's transform”.
Its equation `Legendre transform H` at lines 464–472 fixes a finite dimensional
Euclidean space R^n and a real-valued Hamiltonian H(x,p). H is C^1 jointly,
bounded and uniformly continuous on R^n times every positive-radius momentum
ball, convex in p for every x, and superlinear uniformly in x: for every real
threshold A there is a momentum radius, independent of x, beyond which
H(x,p)/|p| exceeds A. The chapter's standing convention (line 17) is convexity
in momentum. The source explicitly says at lines 529–530 that C^1 can be
omitted from the duality theorem; the later remark explains using a convex
subgradient instead. Quantifiers over x, p and v range over all of R^n.

The definition at lines 488–500 is L(x,v) = sup_p (p dot v - H(x,p)), with
real codomain; its finiteness must be proved from the standing assumptions.
It must denote the least upper bound, not an arbitrary selected value.
There are no quotient representatives. The definition is not an assertion
about a conjugate with infinite values for arbitrary H.

## Verdict and scope

Verdict: PASS

The definition and note faithfully encode Definition 2.13 on its stated
convex-superlinear domain. The note also accurately discloses the totalization
outside that domain; that totalization must not be read as an extended-real
Legendre transform. I read no other system's comparison before writing this one.

## Binder and dependency inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, determining `EuclideanSpace ℝ (Fin n)` | standing |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `x : EuclideanSpace ℝ (Fin n)`, arbitrary position | source |
| `v : EuclideanSpace ℝ (Fin n)`, arbitrary velocity | source |
| `p : EuclideanSpace ℝ (Fin n)`, bound variable of the supremum in `conjugate` | source |
| `E` in the dependency `conjugate`, instantiated here to this Euclidean space | typing |
| `NormedAddCommGroup E` in `conjugate`, the canonical Euclidean instance | typing |
| `NormedSpace ℝ E` in `conjugate`, the canonical Euclidean instance | typing |
| `f : E → EReal` in `conjugate`, instantiated to the coercion of `H x` | typing |
| The dual functional argument of `conjugate`, instantiated to `innerSL ℝ v` | typing |

There are no project-defined structure fields or bundled mathematical
hypotheses in this definition's closure. `conjugate` is a definition, not a
bundle, and unfolds to `⨆ p, (functional p : EReal) - f p`
(`lean/AnalysisBase/Spec/Convex/Basic.lean:35`). The real inner-product-space
instances supply the standard Euclidean dot product, not an additional
assumption on H. H's standing regularity assumptions are not binders of the
total Lean definition; their role is to validate its interpretation as a
finite supremum. The note states this explicitly.

## Source against note, and note against Lean

The citation resolves to `bibliography/mfgv10_nn.bib:16356`; the source
`literature/books/Tran2021/chapter2-HJ.tex:488` prints exactly the supremum
formula and the following remark explicitly requires checking finiteness.
The move into `Spec/` is recorded at `docs/SPEC_CHANGES.md:774` and is described
as preserving the body. There is no relevant entry among the source misprints.

The entire body at
`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` is
`(conjugate (fun p => (H x p : EReal)) (innerSL ℝ v)).toReal`.
The functional evaluates to `inner ℝ v p`; symmetry of the real inner product
makes this the source's `p · v`, with the correct sign before H. The note's
separate explanation of the extended-real supremum and subsequent conversion
is exact. There is no challenge for this definition, as requested.

The docstring's short phrase “real-valued Legendre transform” has to be read
with the source's finiteness domain and the note's explicit caveat; it is not
an unconditional assertion that arbitrary Hamiltonians have finite conjugates.
For example, in dimension one, H identically zero and v=1 have genuine
conjugate +infinity and this total definition returns zero. This is an
out-of-domain diagnostic, not a counterexample to the source definition:
H fails the standing superlinearity assumption. The note makes that exact
behavior visible rather than representing zero as the supremum.

## Separate definition verdicts

- Body — PASS. On the source domain it is precisely the least upper bound of
  the displayed affine expressions. The embedding into EReal avoids an
  unbounded real supremum during the computation.
- Carrier/type — PASS. The arguments are the source's Euclidean x and v and
  a real Hamiltonian; the real result matches the source on its finite domain.
  Totalization beyond that domain is documented, with no claim of extended-real
  equality there. In dimension zero the domain is a singleton and the answer
  is `-H 0 0`, so this endpoint introduces no problem.
- Independence of representatives — PASS. There is no quotient or almost
  everywhere representative. Extensionally equal H give equal supremum
  families and equal outputs.
- Characterization — PASS on the source domain. Convexity of a finite convex
  function on all of Euclidean space gives continuity; superlinearity makes
  `p · v - H(x,p)` tend to minus infinity. A maximum therefore exists on a
  compact ball, so the EReal supremum is the unique finite least upper bound.
  This is also implemented by
  `exists_lagrangianOfHamiltonian_maximizer` at
  `lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean:41`.
- Arbitrary choice/junk — PASS on the source domain. There is no
  `Classical.choose` selecting a value of L. `toReal` is a deterministic
  conversion and its infinity fallback is unreachable under the standing
  assumptions by the preceding maximum argument. The supremum cannot be
  minus infinity even for arbitrary H, since p=0 gives the finite value
  `-H(x,0)`.

## Adversarial checks and validation

The domain is inhabited: H(x,p)=|p|^2/2 is smooth, convex, uniformly
superlinear and bounded uniformly continuous on every momentum ball. Its
conjugate is |v|^2/2, checked independently by completing the square and by
`lagrangianOfHamiltonian_mechanical`. No integral, derivative, division by a
variable, compact-support claim, L-infinity dual representation, or weak-L1
compactness argument is involved. StrongDual here is the continuous dual of a
finite dimensional real Euclidean space; no vector-valued hypothesis is hidden.
The definition remains readable and its identified use is precisely the
subsequent Cauchy value and Hamilton–Jacobi formulas.

The audit's `mfg.py coherence` run printed no statement-specific warnings.
It exited with the global problem `docs/ledger.csv is out of date` and an
informational count of upstream declarations lacking notes; this comparison
does not claim a clean global coherence gate. No parameterless Prop premise
occurs in the inspected definition closure. No build or audit-recording command
was run. The final comparison is checked with `mfg.py audit-form`.
