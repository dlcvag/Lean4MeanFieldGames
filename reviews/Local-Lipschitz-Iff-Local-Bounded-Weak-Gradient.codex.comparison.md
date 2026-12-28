# Fidelity comparison: Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient

Audit by codex, 2026-12-09. Source files were inspected under `literature/` in the shared main checkout;
this worktree has no literature directory. No other system comparison was read.
Citation discovery displayed source references and Fidelity excerpts from the notes
before this reconstruction; complete note reading followed the reconstruction.
This is a procedural limitation relative to the requested source-before-note order.

## Source premises reconstructed before opening implementation or challenge

Evans–Gariepy (2015), §4.2.3, Theorem 4.5, printed pp.155–156:
for an open U⊆Rⁿ, f:U→R has a locally Lipschitz representative iff
f∈W_loc^{1,∞}(U). Sobolev functions are identified almost everywhere;
the continuous representative is essential in the reverse direction.
Weak partial derivatives satisfy ∫f ∂ᵢφ=−∫gᵢφ for every C_c¹ test
and each coordinate. Bounds are local on relatively compact sets.
Evans (2010), §5.8.2, Theorem 4, printed p.294, states the global
bounded C¹-domain version, proves the Euclidean mollification estimate,
and on p.295 explicitly extends the equivalence to any open U locally.
The Euclidean proof bounds the Lipschitz constant by the essential
Euclidean norm bound on the gradient, with no dimension loss; the
forward bound follows from the operator norm of the derivative.
Evans §5.8.3, Theorem 6 also asserts a.e. differentiability of every
locally Lipschitz function. No global boundedness of a function on Rⁿ
is needed for the local Sobolev conclusion. The representative depends
on the a.e. class, and local constants may depend on the compact set.

## Binder and hypothesis classification

Rows cover explicit and implicit parameters, nested hypotheses, and quantified conclusion witnesses. Repeated binders across the named targets have the same classification unless distinguished below. There are no additional project-defined structure fields hidden in these signatures.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | standing |
| U : Set ℝⁿ | source |
| hU : IsOpen U | standing |
| u : ℝⁿ → ℝ (extension outside U is irrelevant) | typing |
| v : ℝⁿ → ℝ, existential local Lipschitz representative | source |
| g : ℝⁿ → ℝⁿ, existential weak gradient | source |
| K : Set ℝⁿ in the local bound | source |
| K ⊆ U | source |
| IsCompact K | source |
| L : ℝ≥0, existential bound after K | source |
| i : Fin n, coordinate test index | source |
| φ : ℝⁿ → ℝ, test function | source |
| ContDiff ℝ 1 φ | source |
| HasCompactSupport φ | source |
| x : ℝⁿ in a.e. assertions and integrals | typing |
| tsupport φ ⊆ U | source |

## Source against note; note against Lean

The full local equivalence in Evans–Gariepy Theorem 4.5 and Evans's p.295
remark appears. Both directions are asserted; the left side asks for an a.e.
representative, not pointwise regularity of u itself. On the right there is one
weak gradient g, not a separately chosen gradient for each compact set. Each
compact K⊆U gets its own L. The tests have topological support inside U,
not merely support compact in the ambient space. In the prose `supp φ` has
the usual closed support meaning, confirmed explicitly by Fidelity's `tsupport`.
The weak integrals over all ℝⁿ are equivalent to integrals over U because the
test and its derivative vanish outside a compact subset of U.

Independent proof sketch: for a locally Lipschitz representative, work on
relatively compact neighborhoods, extend locally by a Lipschitz extension,
and apply the global forward theorem. Compactness gives finite local bounds
and a locally essentially bounded weak gradient, independent a.e. of the
extension. Conversely, on a ball compactly contained in U, mollify using only
values from a slightly larger compact ball. The local bound on g gives uniform
Lipschitz bounds for the mollifications, and they converge a.e. and locally
uniformly to a representative. On overlaps two continuous representatives agree
a.e., hence everywhere; patch them and extend arbitrarily outside U. This
proves the equivalence without any boundary regularity or convexity of U.

## Definitions, dependence, vacuity and traps

Body/carrier: PASS, LocallyLipschitzOn quantifies a Lipschitz neighborhood at
each point of U, and LocallyIntegrableOn quantifies integrability locally at
points of U. The latter was checked in Mathlib: it is not local integrability
of the restricted measure at every ambient boundary point, which would impose
unwanted boundary control. On open U it is precisely L¹_loc(U). Locally
integrable plus essentially bounded on every compact is L∞_loc(U), and the
existence of the Lipschitz representative also supplies the corresponding
local bound on u. EuclideanSpace and WithLp conventions retain the Euclidean
norm of the vector gradient.

Representative independence: PASS, every equality and bound concerning u and g
is a.e. on the relevant restricted measure; arbitrary changes outside U do not
matter. v is pointwise locally Lipschitz only on U. Characterization: PASS, all
C_c¹(U) tests and all coordinates occur, and a compact neighborhood of every
point gives the standard local Sobolev condition. Arbitrary choice: PASS, the
existential v,g and local L are constrained by their full conclusions, not by
a default-valued construction. v,g may depend on u,U; L additionally depends
on K and g. No global L is accidentally asserted on a disconnected or unbounded
open set.

The zero function with v=g=0 works on any open U; affine functions give nonzero
examples. Empty U and n=0 are harmless. The C¹ tests have genuine derivatives,
and compact support strictly inside U makes both weak integrands integrable,
even if u is badly behaved near the boundary or outside U. No junk integral
can turn the weak-gradient condition into a tautology. This handles the
restricted-measure support trap, does not infer weak compactness from L¹ bounds,
and makes no (L∞)*=L¹ assertion. This is the full local characterization with
both implications, not a restricted smooth-function replacement.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` returned “1078 notes, 0 problems”. It printed no warning for this note or its statement closure, including no nullary Prop warning. The five unrelated warnings concern open tasks FGU-MAIN-CONGESTION, FGU-MAIN-SIMPLE-POWER, GPSM15-PARAMETER-LEMMA, GPSM15-PARAMETER-REMARK and GPSM16-PARAMETER-LEMMA; none concerns these declarations. The aggregate notice about 426 undocumented upstream declarations is not a statement-specific warning.

The production signatures and corresponding challenge signatures were compared as text and agree exactly. This is a fidelity audit, not a fresh kernel replay or build. No other comparison or seeded-test fixture was consulted.

Verdict: PASS

Reason: the stated mathematical conclusions match the note and challenge, with
source differences disclosed and justified above; no excess assumption, false
quantifier, or junk-value weakening was found. The procedural caveat above
limits the audit process, not this mathematical verdict.

Form validation: `mfg.py audit-form` was run on this comparison; its final result
is recorded with the batch validation.
