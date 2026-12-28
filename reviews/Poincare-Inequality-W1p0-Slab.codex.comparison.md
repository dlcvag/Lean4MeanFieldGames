# Fidelity comparison — Poincaré inequality on a slab

Auditor: codex. This comparison was prepared independently, without reading other
systems’ comparisons. Only the requested comparison file is changed.

## Source reconstruction (written before opening the note or Lean)

Source: `literature/books/foundations/Brezis2011.pdf`, bibliography key
`brezisFunctionalAnalysisSobolev2010`. Printed pages are used below (PDF offset 15).
Chapter 9, §9.1, p. 263 fixes an open subset of Euclidean R^N, real scalar
functions modulo almost-everywhere equality for Lebesgue measure, and 1 ≤ p ≤ ∞.
The weak derivatives are L^p functions characterized by integration by parts
against compactly supported smooth tests inside the open set. The displayed
Sobolev norm is the value norm plus the sum of coordinate derivative norms;
equivalent finite-dimensional gradient/product norms may change constants.

Corollary 9.19 and Remark 21, p. 290: for every bounded open Ω and 1≤p<∞ there exists a finite C=C(Ω,p) such that ||u||_p≤C||∇u||_p for all u∈W₀¹ᵖ(Ω). Remark 21 also covers finite-measure domains and domains with bounded projection on some axis, without regularity of the boundary. Section 9.4, pp. 287–288 defines W₀¹ᵖ as the W¹ᵖ closure of C_c¹(Ω); Remark 18 allows C_c∞ equivalently. The source does not state this corollary for p=∞, nor a particular slab-width constant. A closure-space endpoint or a quantitative width version needs to be identified as an extension. Constants must be uniform over u.

Verdict: PASS — the bounded-domain estimate and slab extension have the correct uniform constants; the closure-space infinity endpoint is a valid, disclosed strengthening.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| n : ℕ | standing | N=n+1 encodes positive Euclidean dimension. |
| Omega : Opens (EuclideanSpace ℝ (Fin (n+1))) | standing | Domain carrier and isOpen field from Chapter 9. |
| p : ENNReal | ruled (plan.md, section 14, Endpoints) | Source finite range plus a justified infinity endpoint below. |
| [Fact (1 ≤ p)] | source | Lower bound, with Fact.out; no loss of p=1. |
| i : Fin (n+1) | source | One axis with bounded projection, Remark 21. |
| a : ℝ | source | Lower endpoint of the bounded projection. |
| b : ℝ | source | Upper endpoint of the bounded projection. |
| hab : a ≤ b | source | Consistent endpoints of the containing interval. |
| hOmega : ∀ x∈Omega, x i∈Icc a b | source | Every domain point lies in the closed slab. |
| u : W1p volume Omega p (slab target) | source | Every Sobolev class considered. |
| hu : u∈w1p0Submodule volume Omega p | source | Membership in the closure of compactly supported tests. |
| hb : IsBounded Omega (bounded target) | source | Corollary 9.19 boundedness. |
| C : ℝ (bounded target existential) | source | Finite constant before the universal input. |
| u : W1p volume Omega p (bounded target universal) | source | Every class after choosing C. |
| u∈w1p0Submodule (bounded target antecedent) | source | The same zero-space requirement. |
| w1p0Submodule closure-of-test-jets membership | source | C_c∞ closure; finite-p equivalence with the source C_c¹ closure is Remark 18. |
| W1p carrier: Lp jet (value, gradient) | source | Both components are Lp classes for restricted Lebesgue measure. |
| W1p membership: weak integration-by-parts identity | source | All directions and smooth compactly supported scalar tests. |
| TestFunction.toFun | source | Arbitrary real scalar test. |
| TestFunction.contDiff' | source | Smoothness of the test. |
| TestFunction.hasCompactSupport' | source | Compact topological support. |
| TestFunction.tsupport_subset' | source | Support lies inside the open domain, not just in the restricted measure space. |

## Source against note; note against Lean

Implementations: `lean/AnalysisBase/Sobolev/BrezisCrosswalk.lean:61` and `:72`.
Contracts: `Challenges/AnalysisBase/Sobolev/BrezisSobolevWholeSpace.lean:55` and `:66`.
The bounded-domain target is Corollary 9.19's estimate; the first target is
Remark 21's bounded-projection case, with an explicit width constant. The note
plainly distinguishes Brezis's p<∞ from its closure-space p=∞ extension and
identifies the norm-equivalence consequences as consequences, not extra targets.
It does not claim the finite-measure-only extension of Remark 21 is proved here.

The gradient norm is the Lp norm of its Euclidean length. This convention is
equivalent to the source coordinate-gradient convention; the direct proof below
also validates the specific width coefficient with this norm. There is no
boundary smoothness, connectedness or compact-support premise on u itself.

## Independent quantitative proof and endpoint

For a smooth compactly supported test in Ω, its zero extension is smooth on
R^N. On each line parallel to coordinate i, the fundamental theorem of calculus
gives abs(u(t))≤∫_a^b abs(∂ᵢu(s)) ds. For 1≤p<∞, Hölder on an interval of length
L=b−a and integration over t give ∫ abs(u)^p≤L^p∫ abs(∂ᵢu)^p. Integrating over
other coordinates yields ||u||p≤L||∂ᵢu||p≤L||∇u||p. For p=∞ the same line
identity gives sup abs(u)≤L sup abs(∂ᵢu). Norm-continuity passes either inequality
to the closure of the test jets. Thus the infinity endpoint is valid for the
actual `w1p0Submodule`, even though at infinity it is smaller than all Lipschitz
functions with pointwise zero boundary values. This is the disclosed extension
permitted by `plan.md`, section 14; it does not reuse finite-p density at infinity.

## Constants, vacuity and junk values

The slab constant is exactly b−a and is independent of u,p and tangential
extent. The second target has `∃ C, ∀ u, ...`, not `∀ u, ∃ C`.
Its proof takes a ball about zero containing Ω and the slab in coordinate zero;
C=2 max(R,0), which may depend on Ω and n but not u, and can be uniform in p.
This is stronger than the source's allowed Ω,p dependence. There are no
infinite constants or raw derivatives/integrals in the conclusion.

A ball contained in a slab of positive width with any nonzero smooth interior
bump realizes the hypotheses, including p=∞. When a=b, positive-dimensional
openness forces Ω empty, and both norms vanish. The absence of a nonempty-domain
hypothesis is therefore correct. On the whole space, dilating a fixed nonzero
bump gives ||u_R||p/||∇u_R||p proportional to R (also at infinity), confirming
that the slab or boundedness premise is substantive. This is an estimate on
all of W₀¹ᵖ, not a disguised smooth-function target.

## Definitions, representatives and known traps

The local `W1p` and `w1p0Submodule` abbreviations are in
`lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:72` and `:79`.
I unfolded their upstream meanings in
`.lake/packages/TauCeti/TauCeti/Analysis/Sobolev/W1p/Basic.lean:322`
and `W1p/Zero.lean:126`: the space is the closed weak-gradient graph in
Lp of the Euclidean value-gradient jet; the zero space is the closure of
actual test-function jets, not a predicate claiming a theorem.

- **Body: PASS.** The weak-gradient condition is the integration-by-parts identity
  for every direction and test. Its test products are integrable by local Lp/L¹
  control and compact support, including p=1 and p=∞; there is no junk integral.
- **Carrier/type: PASS.** Real scalar values and finite-dimensional vector gradients
  have the requisite completeness. The jet norm is equivalent to Brezis's displayed
  sum norm. No assumption of arbitrary Banach-valued Sobolev estimates is made.
- **Independence of representatives: PASS.** Value and gradient are Lp classes;
  norms and a.e. identities respect these classes. Uniqueness of distributional
  derivatives makes the value projection injective.
- **Characterization: PASS.** The graph identity is equivalent to weak
  differentiability, not just a sufficient condition for it. Test functions have
  `tsupport ⊆ Ω` as well as compact support, as checked in
  `.lake/packages/mathlib/Mathlib/Analysis/Distribution/TestFunction.lean:67`.
  Thus the restricted-measure compact-support trap is avoided. When used,
  the zero space is precisely the indicated Sobolev closure; for finite p this
  equals Brezis's C_c¹ closure by Remark 18, p. 287.
- **Choice: PASS.** Lp function coercions may choose representatives, but none of
  these choices changes the class-level assertions. No zero fallback is used to
  supply a missing gradient or integrability hypothesis.

No identification of the dual of L∞ with L¹ occurs. No weak sequential compactness
of an arbitrary L¹-bounded family is assumed. The finite-dimensional gradient
codomain is adequate for every vector-valued operation here.

## Mechanical checks and scope

`mfg.py coherence` returned `coherence: 1656 notes, 0 problems`. It reported no
argument-free Prop warning for these statements. Its sole notice was the global
backlog of 381 upstream declarations without notes; this is not an additional
hypothesis of the audited theorem. The local definition closures inspected above
contain no hidden fixed-claim assumption.

The implementation and challenge explicit signatures were compared after removing
whitespace; they agree. Inherited namespace/section variables were also read.
This is a fidelity audit by source and definition inspection, not a new kernel
replay. No audit record, approval, review command or git write was performed.
The comparison form is checked with `mfg.py audit-form`.
