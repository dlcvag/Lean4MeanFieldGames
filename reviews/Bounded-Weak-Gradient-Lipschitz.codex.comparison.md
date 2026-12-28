# Fidelity comparison: Bounded-Weak-Gradient-Lipschitz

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
| L : ℝ≥0 | source |
| u : ℝⁿ → ℝ | source |
| g : ℝⁿ → ℝⁿ | source |
| hu : LocallyIntegrable u volume | source |
| hg : LocallyIntegrable g volume | source |
| hbdd : a.e. Euclidean norm of g ≤ L | source |
| hweak : weak integration-by-parts identity for all i,φ | source |
| i : Fin n, coordinate test index | source |
| φ : ℝⁿ → ℝ, test function | source |
| ContDiff ℝ 1 φ | source |
| HasCompactSupport φ | source |
| x : ℝⁿ in a.e. assertions and integrals | typing |
| v : ℝⁿ → ℝ, existential L-Lipschitz representative | source |

## Source against note; note against Lean

The target correctly asks for an a.e. equal L-Lipschitz representative, not
pointwise Lipschitz continuity of an arbitrary rough representative. All stated
weak derivatives are represented by a single locally integrable vector g; its
norm bound is Euclidean. The fixed L precedes the a.e. bound and weak tests.
The note's global setting and sharp constant follow from the source's Euclidean
mollification argument; no extension operator or domain constant is needed.
No boundedness of u on the whole space is assumed or used.

Independent proof sketch: smooth mollifications of u have gradient equal to
mollifications of g by the weak identities. Their gradient norm is at most L
by positivity and mass one, so each is globally L-Lipschitz. At a Lebesgue point
of u their values converge, giving pointwise boundedness at one anchor. A
compactness/diagonal argument or equicontinuity then gives a locally uniform
L-Lipschitz limit v agreeing a.e. with u by the Lebesgue differentiation theorem.
This removes the need to assume local essential boundedness of u separately.
In dimension zero the unique domain point gives the trivial representative.

## Common definition and source checks

The bibliography keys resolve to Evans–Gariepy's 2015 revised edition and
Evans's 2010 second edition. The inspected printed statements and proofs are
those listed in the premise reconstruction. The global Euclidean version follows
from the same ball/mollification argument; it is not an assertion about arbitrary
nonconvex domains with the sharp global Lipschitz constant. The local-domain
version is separately stated in the third audited note.

Body/carrier: PASS, the domain is EuclideanSpace with its L² norm, not Fin n→ℝ
with a sup norm. WithLp.toLp 2 turns the coordinate derivative tuple into that
Euclidean vector. LipschitzWith uses the same metric. LocallyIntegrable is local
Lebesgue integrability of actual representatives, hence supplies integrability
on compact sets. Compactly supported C¹ tests have compactly supported continuous
first derivatives, so the weak identities are genuine finite integrals. No
L∞ dual representation or weakly convergent subsequence from L¹ boundedness is
asserted. Finite-dimensional real gradients have the needed vector structure.

## Representatives, dependence, vacuity and junk values

Representative independence: PASS; changing u or g on null sets changes neither
the local integrability assumptions, norm bound nor weak identities. The
conclusion identifies v a.e. and thus respects that equivalence. Characterization:
PASS, the identity tests every coordinate and C_c¹ function, which is precisely
the weak gradient, not a condition only on selected tests. Arbitrary choice:
PASS, v is existential, with no choice-dependent fallback built into the meaning.
The continuous representative is in fact unique on Euclidean space if one
requires a.e. equality, though uniqueness is not part of the target.

v may depend on u,g,L,n, but its Lipschitz constant is exactly L, without a
hidden dimension factor. Let u(x)=a·x+b and g=a with ‖a‖≤L to witness all
premises. Altering u at one point illustrates why the a.e.-representative
conclusion is necessary. All derivatives in hweak are of C¹ tests; local
integrability times compactly supported bounded test factors makes both sides
genuine integrals. There is no fderiv of the rough u. No divisions occur.
The conclusion is the full advertised Lipschitz-representative theorem.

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
