# Fidelity comparison: Interval-Sobolev-Zero-Dual-Bounded

Auditor: codex (OpenAI), 2026-12-07. No other comparison or seeded-test fixture read.

## Source premises, recorded before opening the note body or Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), chapter 8, Proposition 8.14, pp. 219–220, with §8.2
pp. 202–203, §8.3 p. 217 and Proposition 8.13 p. 218. The bibliography key
`brezisFunctionalAnalysisSobolev2010` identifies the 2011 book. I read the local
`literature/books/foundations/Brezis2011.pdf` in the main checkout at
``; the worktree has no
`literature/` directory. I also visually inspected printed p. 220 (PDF page 235).
Only citation metadata was consulted to locate this source before this record.

The standing interval is a nonempty open interval I = (a,b), possibly unbounded
in the chapter; this clause of Proposition 8.14 requires bounded I, hence real
finite endpoints a < b. The functions and functionals are real. Fix any
1 ≤ p < ∞ and its Hölder conjugate q, including q = ∞ when p = 1. W^{1,p}(I)
consists of L^p equivalence classes with a weak first derivative in L^p, tested
against C_c^1(I) (equivalently C_c^∞(I), §8.2 Remark 1). W_0^{1,p}(I) is the
closure of C_c^1(I) in W^{1,p}; C_c^∞ gives the same closure (§8.3 Remark 14).

For every continuous linear functional F on W_0^{1,p}(I), there exists a
coefficient f1 in L^q(I), chosen once for F, such that for every u in that whole
Sobolev space F(u) = ∫_I f1 u'. The coefficient need not be unique. To obtain
the norm equality ||f1||_q = ||F||, the bounded-interval proof on p. 220
explicitly equips the domain with the derivative norm ||u'||_p. Proposition
8.13 makes this a genuine equivalent norm. The preceding two-coefficient
assertion uses ||u||_p + ||u'||_p and a different dual norm. These two dual
norms must not be silently identified. The norm-preserving extension is by
Hahn–Banach on the derivative image, then scalar L^p duality. No positivity,
extra regularity, preselected representation, or restriction to smooth test
inputs is assumed for F. Witness f1 may depend on I, p and F, but not on u.

The printed last proof paragraph writes the derivative map with domain W^{1,p}
after explicitly changing the norm on W_0^{1,p}; its injective domain must be
W_0^{1,p}. Nonzero constants on a bounded interval show why the unrestricted
domain would not be injective. This source issue will be checked against the
project's recorded misprints and the note's reading after this premises record.

## Verdict and scope

Verdict: PASS

The note and both the production and challenge signatures state the full
bounded-interval, gradient-norm assertion, including p = 1. They do not
substitute the ambient sum-dual norm for the derivative-dual norm and do not
assume a representer as an input. There are no excess hypotheses.

Inspected after the source reconstruction: the requested note;
`lean/AnalysisBase/Spec/Sobolev/Interval.lean` (the definitions);
`lean/AnalysisBase/Sobolev/IntervalDual.lean`, especially lines 533–619;
`Challenges/AnalysisBase/Sobolev/IntervalDual.lean`, lines 62–74;
`docs/SPEC_CHANGES.md`, the 2 December carrier change and 4 December definition
move; and `paper_registry/misprints/Brezis2011.md`.

## Binder and hypothesis inventory

The table includes quantifiers in the conclusion and the fields and defining
conditions of the project objects in the statement's closure. The normed and
linear structures of Lp, StrongDual, Opens, and Submodule are upstream Mathlib
structures; the mathematical content they impose is also made explicit below.

| Binder or hypothesis | Classification | Meaning and source check |
|---|---|---|
| `a : ℝ` | source | Finite left endpoint of the bounded interval. |
| `b : ℝ` | source | Finite right endpoint. |
| `hab : a < b` | standing | The source's nonempty interval convention. |
| `p : ℝ≥0∞` | typing | Extended nonnegative encoding of the exponent. |
| `[Fact (1 ≤ p)]` | source | Lower endpoint included; `Fact` only packages the inequality. |
| `hp_top : p ≠ ⊤` | source | Finite p in Proposition 8.14; endpoint obstruction checked below. |
| The constructed open carrier's `carrier := Set.Ioo a b` | source | Exactly (a,b); there is no variable disconnected set in this target. |
| The constructed open carrier's `is_open' := isOpen_Ioo` | typing | Proved openness, no extra assumption. |
| Real scalars and restricted Lebesgue measure | standing | The book's scalar spaces on I. |
| `F : StrongDual ℝ (intervalSobolevZero I p)` | source | Every bounded real linear functional, initially continuous for the equivalent sum norm. |
| F's underlying map on the entire zero-boundary space | source | Not restricted to smooth inputs. |
| F's additivity | source | Part of being a linear functional. |
| F's real homogeneity | source | Part of being a real linear functional. |
| F's continuity | source | Part of being in the continuous dual; not a chosen bound or representer. |
| `IntervalJet I p`, first Lp coordinate | source | Value class u. |
| `IntervalJet I p`, second Lp coordinate | source | Derivative class g. |
| `IntervalJet`'s `WithLp 1` product norm | standing | The sum norm on p. 203, including when the exponent p is 2. |
| `intervalSobolevZero`'s carrier: closure of the span of test jets | source | The p. 217 closure definition; the test jets already form a vector space. |
| The carrier's zero-membership proof | typing | Supplied by span and topological closure, not assumed of F. |
| The carrier's addition-closure proof | typing | Supplied by span and topological closure. |
| The carrier's scalar-closure proof | typing | Supplied by span and topological closure. |
| Test-jet `x : IntervalJet I p` | typing | Pair of equivalence classes being admitted to the generating set. |
| Test-jet witness `φ : ℝ → ℝ` | source | A test function extended by zero from I. |
| `ContDiff ℝ 1 φ` | source | C¹ test function. |
| `HasCompactSupport φ` | source | Ambient compact support. |
| `tsupport φ ⊆ I` | source | Support contained in the open interval, not merely compact for a restricted measure. |
| `x.fst =ᵐ[volume.restrict I] φ` | source | Value class of the test function; independent of representatives. |
| `x.snd =ᵐ[volume.restrict I] deriv φ` | source | Its actual classical derivative class. |
| Each subtype membership proof for `v` | typing | Certifies membership in that closure; no extra semantic field. |
| `∃ f₁ : Lp ℝ (ENNReal.conjExponent p) (volume.restrict I)` | source | One conjugate-exponent coefficient for each F. |
| `∀ v : intervalSobolevZero I p` in representation | source | Formula holds on the whole space. |
| `x : ℝ` bound by the product integrand and integral | standing | Lebesgue integration variable on I; not an extra parameter of the witness. |
| `Integrable (fun x => f₁ x * v.snd x) ...` | standing | Integrability implicit in the source formula, guaranteed by Hölder. |
| `F v = ∫ x in I, f₁ x * v.snd x` | source | Positive sign here; distributional notation is F = −f₁′. |
| `M : ℝ` in the least-bound set | typing | A real candidate for the derivative-dual norm. |
| `0 ≤ M` | standing | Norms and operator bounds are nonnegative. |
| `∀ v` in `abs (F v) ≤ M * norm v.snd` | source | Uniform bound over the whole space for the derivative norm. |
| `IsLeast ... ‖f₁‖`: membership and comparison with every admissible M | source | Exactly the norm-preserving conclusion using the derivative norm. |

## Source against note; note against Lean

The note identifies Proposition 8.14's final bounded clause and states the
gradient-norm reading explicitly in its Statement and Fidelity. Its two
numbered conclusions are the two conjuncts of the target. In particular
`IsLeast` supplies BOTH that `‖f₁‖` is an admissible bound and that it is at most
every admissible bound. It is stronger than an isolated lower bound, and is
not an infimum of an empty set. The bounded source case is completely covered:
finite a < b, all 1 ≤ p < ∞, and arbitrary F. At p = 1 the coefficient lies in
L∞, as it should. Neither a Poincaré constant nor the gradient estimate is an
input premise.

Production and challenge repeat the same signature, including the witness
space, integrability, order of quantifiers, and `IsLeast`. The challenge imports
only Mathlib and the Sobolev Spec; it does not import the solution. The ordinary
StrongDual norm still uses the sum norm, but it never occurs in the conclusion.
Continuity in either equivalent norm is the same. The source proof makes just
this change of norm; no unjustified numerical equality of equivalent norms is
used. The target is a full representation theorem for every continuous
functional, with exact optimal bound, not a preparatory lemma.

## Definition checks

**Body: PASS.** `IntervalJet` is the WithLp-1 product. `intervalSobolevZero` is
the topological closure of the real span of C¹ compactly supported jets whose
topological support lies inside I. `deriv` is taken only on globally C¹ φ.
On an open interval, such functions are exactly zero extensions of C_c¹(I).
The span adds nothing: sums and real multiples remain such jets. Thus this is
the source's closure, not the ambient product or just the collection of tests.

**Carrier/type: PASS.** Real scalar Lp classes for restricted Lebesgue measure
are the appropriate carrier. Ambient Lp×Lp closure equals closure in W^{1,p}:
integration against each compactly supported C¹ test and its derivative is
continuous by Hölder, so the weak-derivative graph is closed, and every test jet
lies in it by integration by parts. The resulting norm is the source's sum
norm. Taking a subtype does not introduce a new analytic hypothesis.

**Representative independence: PASS.** The generating equalities are a.e.
equalities, and the norm and closure are on Lp classes. Changing either chosen
Lp representative on a null set changes neither the set nor any pairing.
Hölder makes every displayed product integrable. Weak derivatives are unique
a.e. on open I, so the second coordinate is truly a derivative rather than
arbitrary additional data.

**Characterization: PASS.** Closure of test jets gives exactly W_0^{1,p}, not
just a consistent collection of examples. In one dimension with finite p,
the standard continuous representative has zero values at a and b; conversely
zero-trace Sobolev functions are approximable by these tests. The inspected
implementation also uses `mem_intervalSobolevZero_Ioo_iff` and Poincaré, rather
than postulating the needed gradient estimate inside a bundle.

**Arbitrary choice: PASS.** The space is defined by span and closure without
choosing representatives or derivatives. Lp's coercion chooses representatives,
but the preceding a.e.-invariance removes that choice from the mathematics.
Hahn–Banach can choose different witnesses f₁; existential nonuniqueness is
intended (Brezis Remark 19). The assertion does not claim a canonical choice.
`IsLeast` uses neither `sSup` nor `sInf` and has no empty-set fallback.

## Independent proof sketch and permitted dependencies

Poincaré gives ||u||_p + ||u'||_p ≤ C(I,p)||u'||_p on this zero-boundary space.
Hence D(u)=u' is injective and transports F to a bounded functional L on its
image in Lp. Its operator norm equals the least nonnegative derivative bound
for F. Hahn–Banach extends L to all of Lp without changing the norm. Scalar Lp
duality on restricted Lebesgue measure (finite here, hence sigma-finite) gives
f₁ in Lq with ||f₁||_q=||L|| and the pairing formula; Hölder gives the explicit
integrability. This works unchanged at p=1, q=∞. This proves the stated result
without any assumption about F beyond the source's continuous linearity.

The witness may depend on a,b,p,F and the nonunique extension, but is chosen
before v and M. It cannot depend on either of those later variables. C(I,p)
is used only to show boundedness and is absent from the final exact norm
assertion. All these dependencies match the source.

## Vacuity, endpoints, junk values, and known traps

There are nontrivial instances, not merely F=0. On I=(0,1), p=2, choose a
nonzero smooth compactly supported φ and take F(u)=∫ φ′u′. It is continuous
and nonzero since F(φ)=∫|φ′|²>0. The zero functional is also allowed; f₁=0
gives the genuine least bound zero. `a < b` precludes an empty interval, and
`1 ≤ p`, `p ≠ ⊤` preclude the invalid Lp ranges. There is no inverse or division
in this signature. Integrability is both explicitly concluded and justified
from the types; no totalized integral is being used as zero accidentally.

The finite-exponent restriction is necessary even for the actual closure
definition extended to p=∞, not just because (L∞)* is larger than L¹. On (0,1)
this closure's derivative coordinate has a continuous representative: an
L∞-Cauchy sequence of continuous test derivatives is uniformly Cauchy.
Therefore F(u)=u′(1/2) is a continuous functional there. Set
φ_n(x)=(x−1/2)η(n(x−1/2)), with fixed smooth η compactly supported near zero
and η(0)=1. These test functions have φ_n′(1/2)=1, uniformly bounded
derivatives, and supports shrinking to {1/2}. For any f₁ in L¹,
|∫ f₁φ_n′| tends to zero by absolute continuity of the integral, whereas
F(φ_n)=1. Thus the claimed L¹ representation at p=∞ is false. This supplies
a concrete justification beyond the note's general endpoint explanation.

The support trap is explicitly avoided by `tsupport φ ⊆ I`. The target is
scalar, so it assumes no unwarranted vector-valued duality. It uses no weak
subsequence extraction from an L¹ bound. No argument relies on classical
pointwise differentiability of a general Sobolev representative. The
hypotheses and conclusion can all be read in ordinary Sobolev and functional
analysis terminology.

## Mechanical checks and source erratum

The read-only `python3 tools/mfg.py coherence` run completed with exit code 0:
1069 notes, zero problems. Its warnings concerned unrelated FGU and GPSM
open tasks; it also reported 426 missing upstream-declaration notes globally.
It printed no warning for this note, and no argument-free Prop warning in
this statement's closure. Inspection of the relevant definitions found no
hidden fixed claim or additional hypothesis.

The p. 220 proof typo identified in the premises section is absent from the
current Brezis misprint list. The actual bounded assertion and this note both
unambiguously use W_0^{1,p}; the typo is in the source proof's map domain, not
the theorem being formalized. This does not invalidate the theorem or its
comparison. The source-proof correction is recorded here for subsequent
misprint-list bookkeeping. Per the explicit scope of this audit, I have not
changed that list or any other file.

No build, audit-recording command, approval command, or git-writing command
was run. This is a statement-fidelity comparison, not a new kernel replay.
