# Fidelity comparison: Lipschitz-Weak-Gradient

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
| hu : LipschitzWith L u | source |
| i : Fin n, coordinate test index | source |
| φ : ℝⁿ → ℝ, test function | source |
| ContDiff ℝ 1 φ | source |
| HasCompactSupport φ | source |
| x : ℝⁿ in a.e. assertions and integrals | typing |

## Source against note; note against Lean

All four advertised conclusions appear: a.e. differentiability, local integrability
of u, local integrability and Euclidean bound of the gradient, and every-coordinate
integration by parts against every C_c¹ test. The note explicitly acknowledges
the a.e. differentiability addition and the sharp constant. Rademacher is Evans
§5.8.3, Theorem 6 and Evans–Gariepy Chapter 3; the weak derivative characterization
is their cited Chapter 4 result. The restriction to global L-Lipschitz functions
is explicit, and the local theorem is separately linked.

Independent proof sketch: Lipschitz functions are continuous and locally
integrable. Rademacher gives a.e. differentiability. At differentiability points
the derivative's operator norm is at most L; Riesz identifies it with the
Euclidean norm of the coordinate gradient, so no √n factor is needed.
Measurability and boundedness give local integrability of this gradient.
Absolute continuity on coordinate lines and Fubini yield the weak identity
against compactly supported C¹ functions. This works for every global Lipschitz
function including unbounded affine ones; no extra L∞ bound on u is needed.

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

Representative characterization: PASS, the derivative is asserted genuine a.e.
in the first conjunct; fderiv's zero value at nondifferentiability points affects
only a null set. The weak gradient and integrals are independent of how that
null-set derivative is filled. A Lipschitz representative itself is fixed, and
two continuous functions equal a.e. on Euclidean space coincide everywhere.
Arbitrary choice: PASS, no Classical.choose supplies the gradient; it is the
explicit fderiv coordinate vector. Derivatives of the C¹ test are genuine at
every point. Thus neither side of the weak identity can exploit junk integrals.

The sharp bound is the given L; no hidden dimension-dependent factor or new
constant appears. Every coordinate and every test is quantified after u,L.
Take u(x)=a·x+b with ‖a‖≤L as a nontrivial witness, or u=0,L=0. For n=0
the one-point space has empty gradient and coordinate tests, and the remaining
claims hold. This is an actual weak-gradient/Rademacher theorem, not a weak
target that presupposes a weak derivative. The p=∞ endpoint is precisely the
bounded-gradient conclusion, not an omitted exponent.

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
