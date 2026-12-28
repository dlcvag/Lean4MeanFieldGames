# Fidelity comparison: ABGU-Weak-Solution

Auditor: codex (OpenAI), 2026-11-23. Scope: `RankingMFPChallenge.IsWeakSolution`.

## Source reconstruction, written before opening the note or Lean

Canonical source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`,
SHA-256 `f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`,
matching `paper_registry/AlmadehBakaryanGomesUcer2026.toml`. The bibliography contains
`almadehRankingMeanFieldPlanning2026`. The governing source is Definition
`def:weak_solution` (lines 370–380), its boundary/Minty remark (383–398), and
the BV and trace conventions (898–926).

Fix a positive time horizon T and the rectangle Ω=(0,T)×(0,1). Coordinates are
ordered (time, space). The Hamiltonian H(x,p) is autonomous, x∈[0,1], p∈ℝ.
The standing structural hypotheses (411–420) are H and H_p of class C¹ on
[0,1]×ℝ, H_pp>0, and H(x,p)/|p|→+∞ as |p|→∞, for every x. The boundary
densities m₀,m_T are C¹ strictly positive probability densities (Assumption
`assump:positivity`, lines 465–467). Define L(x,v)=sup_p(-vp-H(x,p)),
φ⁰(t,x)=((T-t)/T)∫₀ˣm₀+(t/T)∫₀ˣm_T, and F(x,j,m)=mL(x,j/m) for m>0.
For these positive densities, F_j=L_v(x,j/m) and
F_m=L(x,j/m)-(j/m)L_v(x,j/m). Growth assumptions used in the existence
theorem are not additional conditions in the definition of weak solution.

The object being defined is membership of a real scalar potential φ in the
weak-solution class. It must belong to BV(Ω): φ∈L¹(Ω) and its two
distributional derivatives D_tφ,D_xφ are finite Radon measures, characterized
by integration against every smooth compactly supported test in Ω.
D_xφ is nonnegative. Traces are the L¹ boundary traces characterized by the
Gauss–Green formula, not arbitrary assigned boundary values. The temporal
traces agree almost everywhere with φ⁰ at t=0 and t=T. The lateral traces
satisfy φ(t,0)≥0 and φ(t,1)≤1 almost everywhere; equality is not required.

For EVERY η∈C¹(Ω̄) with η_x>0 and η=φ⁰ on ∂Ω, the following number is
nonnegative:

    ∫Ω[-F_j(x,-η_t,η_x)η_t + F_m(x,-η_t,η_x)η_x + ηη_x]
      - [∫Ω(-F_j(x,-η_t,η_x)) dD_tφ
         + ∫Ω F_m(x,-η_t,η_x) dD_xφ + ∫Ω η dD_xφ
         + L(0,0)∫₀ᵀ tr_left φ
         + (L(1,0)+1)∫₀ᵀ(1-tr_right φ)].

The measures and traces are uniquely determined by the interior L¹ class;
they are not extra free data or assumptions that may encode the desired
inequality. All integrals have their ordinary finite meaning. Test gradients
are strictly positive on the closed rectangle (as needed for the displayed
boundary coefficients and the compactness argument at lines 1420 onward),
so division by density never invokes a zero fallback. Smooth test
coefficients are bounded on Ω̄ and integrable against finite BV derivative
measures. There is no theorem constant or chosen solution witness in this
definition; all listed tests must satisfy the inequality.

This source-only reconstruction was saved before reading the target note,
its Lean definition, or any challenge file. No other panel comparison was read.

## Source against note; note against Lean

Read next: `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Weak-Solution.md`
and `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`,
especially lines 159–214 and the local definitions at 27–114. There is no
separate challenge target for this definition. The citation key resolves in
`bibliography/mfgv10_nn.bib` to the named authors and paper. The source label
and lines in the note are correct. The misprint record contains no change to
this definition. The accepted decisions in
`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Questions 1–3 and 7 and
the Decisions paragraph dated 19 November 2026, record positivity on the
closed rectangle, within-set derivatives, computing L from H, and the
Gauss–Green presentation of traces. These records are evidence of choices,
not instructions to the auditor.

The note transcribes the whole weak-solution predicate: BV regularity,
nonnegative spatial derivative measure, temporal trace equalities, lateral
trace inequalities, every admissible test, and all five terms in the square
bracket. In Lean, the temporal traces are the two fixed functions
`fun x => phi0 T m₀ mT (0,x)` and `fun x => phi0 T m₀ mT (T,x)`;
the lateral traces and derivative measures are existential witnesses.
Nothing asserts equality of lateral traces to 0 and 1. The integrand has
`-FjAlong * partialT + FmAlong * partialX + η * partialX`; the first signed
integral is against `-FjAlong`, and the whole bracket is subtracted.
The signs and the right endpoint coefficient `lagrangian H 1 0 + 1` match
the source exactly. Time precedes space in each pair.

The note deliberately gives a total predicate for arbitrary real T and bare
functions H,m₀,m_T. It explicitly states the zero value of a nonintegrable
volume integral and says when the coefficients and inequality have the
paper's meaning. This is a disclosed extension of the notation, not a claim
that the paper studies singular H or nonpositive horizons. The paper's
interpretation is on T>0 with its standing Hamiltonian and density assumptions.
The definition does not assert an existence or equivalence theorem outside
that setting. In particular, the note no longer silently calls a fallback
integral an ordinary finite integral.

## Binder and hypothesis inventory

Rows include the existential and universal binders in the body, every field
of the two project bundles actually used, and the local helper binders in
the definition closure. Repeated formal parameters are identified with the
same data, not silently treated as new independent hypotheses. No
`HypothesisH`, `HypothesisData`, growth, or lower-bound bundle is an argument
of `IsWeakSolution`; their standing mathematical role is stated above, and
they are not hidden fields assumed by this predicate.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon of Ω; the source interpretation has T>0. The Statement explicitly describes the wider total domain. |
| `H : ℝ → ℝ → ℝ` | source | Autonomous Hamiltonian of Problem 1, extended in its x coordinate for the bare-function representation. |
| `m₀ : ℝ → ℝ` | source | Initial density, used on [0,1] in the source setting. |
| `mT : ℝ → ℝ` | source | Terminal density, used on [0,1] in the source setting. |
| `φ : SpaceTime → ℝ` | source | Potential whose weak-solution membership is defined. |
| existential `μt : SignedMeasure SpaceTime` | source | D_tφ, finite, represented by its zero extension from Ω. |
| existential `μx : SignedMeasure SpaceTime` | source | D_xφ, finite, represented by its zero extension from Ω. |
| existential `φL : ℝ → ℝ` | source | Left boundary trace, up to one-dimensional null sets. |
| existential `φR : ℝ → ℝ` | source | Right boundary trace, up to one-dimensional null sets. |
| `IsBVRect T φ μt μx φ0 φT φL φR` | ruled | Gauss–Green characterization adopted in DESIGN.md Question 7, Decisions of 19 November 2026; equivalence checked below. |
| `IsBVRect` parameter `φ0`, instantiated as φ⁰(0,·) | source | The prescribed initial trace. |
| `IsBVRect` parameter `φT`, instantiated as φ⁰(T,·) | source | The prescribed terminal trace. |
| `IsBVRect.integrable` | source | φ∈L¹(Ω), part of BV. |
| `IsBVRect.carried_t` | typing | Zero extension of an interior derivative measure to the plane; no additional restriction on a measure on Ω. |
| `IsBVRect.carried_x` | typing | Same zero-extension condition for D_xφ. |
| `A : Set SpaceTime` in each carried field | typing | Tests the zero extension on every off-domain measurable set. |
| `MeasurableSet A` in each carried field | typing | Domain on which a signed measure is evaluated mathematically. |
| `Disjoint A (openRect T)` in each carried field | typing | Expresses being outside the original measure domain. |
| `IsBVRect.integrable_initial` | source | L¹ initial trace from Theorem `thm:Gauss--Green-bv`. |
| `IsBVRect.integrable_terminal` | source | L¹ terminal trace from the same theorem. |
| `IsBVRect.integrable_left` | source | L¹ left trace. |
| `IsBVRect.integrable_right` | source | L¹ right trace. |
| `IsBVRect.green_t` | source | Time component of the source Gauss–Green identity, including both outward-normal signs. |
| `ζ : SpaceTime → ℝ` in `green_t` | source | Every ambient C¹ test in the source trace theorem. |
| `ContDiff ℝ 1 ζ` in `green_t` | source | The source C¹ regularity of the test. |
| `IsBVRect.green_x` | source | Space component of the source Gauss–Green identity. |
| `ζ : SpaceTime → ℝ` in `green_x` | source | Every ambient C¹ test in the source trace theorem. |
| `ContDiff ℝ 1 ζ` in `green_x` | source | The source C¹ regularity of the test. |
| `∀ A, MeasurableSet A → 0 ≤ μx A` | source | Nonnegativity of D_xφ as a measure. |
| `A : Set SpaceTime` in nonnegativity | source | All measurable sets, including the harmless zero extension. |
| `MeasurableSet A` in nonnegativity | typing | Restricts measure evaluation to measurable sets. |
| `∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ φL t` | source | Left trace inequality. |
| `t` in the left almost-everywhere condition | source | Almost every t∈(0,T), not every representative value. |
| `∀ᵐ t ∂volume.restrict (Ioo 0 T), φR t ≤ 1` | source | Right trace inequality. |
| `t` in the right almost-everywhere condition | source | Almost every t∈(0,T). |
| universal `η : SpaceTime → ℝ` | source | Every test potential in Definition 1.4. |
| `IsTestPotential T m₀ mT η` | source | Admissibility antecedent for the Minty inequality. |
| `IsTestPotential.contDiffOn` | ruled | C¹(Ω̄) represented by within-set regularity, DESIGN.md Question 2, Decisions of 19 November 2026. |
| `IsTestPotential.partialX_pos` | ruled | Strict positivity on Ω̄, DESIGN.md Question 1, Decisions of 19 November 2026, also used in the source's boundary formulas. |
| `z` in `partialX_pos` | source | Every point of the closed rectangle. |
| `z ∈ closedRect T` in `partialX_pos` | ruled | Same closed-rectangle positivity ruling, DESIGN.md Question 1, Decisions of 19 November 2026. |
| `IsTestPotential.boundary` | source | η=φ⁰ on ∂Ω. |
| `z` in `boundary` | source | Every boundary point. |
| `z ∈ boundaryRect T` in `boundary` | source | Restricts the test equality to the boundary. |
| nonnegative Minty residual for each admissible η | source | The entire variational inequality of Definition 1.4, not a subset of its terms. |
| `SpaceTime := ℝ × ℝ`, real scalar and Borel/Lebesgue instances | typing | Concrete time-space coordinates and standard measure structures, not additional mathematical hypotheses. |
| `T` in `openRect`, `closedRect`, `boundaryRect`, `partialT`, `partialX`, `phi0`, `FjAlong`, `FmAlong` | standing | The same horizon as above in every call. |
| `f : SpaceTime → ℝ` in `partialT`, `partialX`, `FjAlong`, `FmAlong` | source | Instantiated by the admissible η; not an arbitrary derivative witness. |
| `z : SpaceTime` in the partial and along definitions | source | The point at which coefficients are evaluated, on Ω or Ω̄ in use. |
| `H` in `lagrangian`, `DvL`, `Fj`, `Fm`, `FjAlong`, `FmAlong` | source | The same fixed Hamiltonian, not independently chosen coefficients. |
| `x : ℝ` in `lagrangian`, `DvL`, `Fj`, `Fm` | source | Spatial coordinate. |
| `v : ℝ` in `lagrangian`, `DvL` | source | Velocity variable. |
| `p : ℝ` in the Legendre supremum | source | Every momentum p, with the source's minus sign. |
| `w : ℝ` in the derivative defining `DvL` | typing | Bound variable of the same velocity derivative. |
| `j : ℝ` in `Fj`, `Fm` | source | Flux argument, instantiated by -η_t. |
| `m : ℝ` in `Fj`, `Fm` | source | Density argument, instantiated by η_x>0 in source use. |
| `m₀`, `mT` in `phi0` | source | The same prescribed densities. |
| `z : SpaceTime` in `phi0` | source | Endpoint and boundary evaluation point. |
| `y : ℝ` in the two `phi0` integrals | source | Spatial integration variable between 0 and x. |
| `ν : SignedMeasure SpaceTime` in `integralSigned` | source | The corresponding derivative measure μt or μx. |
| `f : SpaceTime → ℝ` in `integralSigned` | source | Exactly the coefficient being paired with that measure. |
| `z` in volume and signed integrals | source | Time-space integration over Ω, or its zero-extended derivative measures. |
| `x` in the two prescribed temporal-trace lambdas and Green boundary integrals | source | Spatial coordinate on the initial and terminal sides. |
| `t` in the lateral boundary integrals | source | Time integration over (0,T), with endpoints of zero measure. |

There are no excess hypotheses. The actual bundles in this closure are
`IsBVRect` and `IsTestPotential`; their fields are all enumerated above.
`perspective`, the classical-solution bundles, and the growth bundles are
not dependencies of this predicate and supply no hidden assumptions.

## Separate definition verdicts

**Body: PASS.** The complete source inequality and all its regularity and
trace conditions occur, with the same quantifier order. Measures and lateral
traces are chosen once before quantifying over η. They cannot depend on the
test to make the inequality hold. The result is a predicate, not an assumed
nullary proposition or a theorem encoded as a bundle field.

**Carrier/type: PASS.** Finite signed Borel measures on ℝ² carried by Ω
represent finite Radon measures on Ω. On a Euclidean space finite Borel
measures are Radon; the two finite Jordan components suffice. A pair of
finite coordinate derivative measures is equivalent to a finite vector
derivative in this finite dimension. Bare scalar functions represent BV
classes and the four L¹ boundary traces. For T>0 the rectangle is a bounded
Lipschitz domain. The wider total type and its exceptional values are
explicit in the note and do not assert a larger source theorem.

**Independence of representatives: PASS.** Changing φ on a Lebesgue null
set in Ω changes no Green identity or integrability condition, hence no
weak-solution membership. Changing either lateral trace on a one-dimensional
null set changes no boundary integral or inequality. Derivative measures
are tied to the interior L¹ class by tests supported in Ω. Testing near
each open side independently then determines that side's trace almost
everywhere; corner values are immaterial. The test η is C¹, not an arbitrary
L¹ representative, and its within-set derivatives depend only on its
restriction to Ω̄. Values of H outside x∈[0,1], of η outside Ω̄, and of φ
outside Ω do not influence the source-domain predicate. Measures vanish
outside Ω, including on its boundary; this prevents spurious boundary
atoms from being exchanged with trace witnesses.

**Characterizes the source: PASS.** One direction of the BV equivalence is
the source Gauss–Green theorem. Conversely, insert every smooth compactly
supported ζ in Ω into the Lean Green identities: boundary terms vanish,
so μt,μx are exactly the distributional derivatives of the integrable φ.
They are finite, so φ∈BV(Ω). Its canonical BV trace satisfies the same
identities; subtracting them and using tests localized at each side proves
equality of the supplied and canonical traces almost everywhere. This
proves the needed equivalence, not just consistency with a subset of BV
functions. The source's three separate signed integrals are retained;
no assumption replaces or removes the Minty inequality. Under the standing
data assumptions φ⁰ has the prescribed cumulative densities at times 0,T
and lateral values 0,1. The closed-rectangle positivity convention is an
expressly recorded ruling, not an unrecorded weakening of the test class.

**Arbitrary choice/junk values: PASS as explicitly delimited in the note.**
The predicate existentially binds mathematical witnesses but computes no
arbitrary `Classical.choose` solution. The Jordan construction in Mathlib
uses a Hahn decomposition internally; its positive and negative measures
are uniquely determined, so the signed integral is independent of the
chosen Hahn set. `fderivWithin`, `deriv`, the real supremum, division, and
Bochner integrals are total operations. Their exceptional values are not
used to justify source-domain solution membership; the next checks give
the analytical reason. No claim of arbitrary-H equivalence to the source
is included in this PASS.

## Vacuity, integrability, and known traps

For T>0, Ω̄ has unique within-set derivatives, including at corners. An
admissible η is C¹ there, so η_t and η_x are continuous. Strict positivity
on the compact rectangle gives η_x≥c>0; the velocity -η_t/η_x has compact
range. Under Assumption 1, superlinearity makes the Legendre supremum finite
and attained, and strict positive H_pp gives the unique optimizer and the
usual C¹ Legendre derivatives. Thus FjAlong and FmAlong are continuous and
bounded on Ω̄. The volume integrand is continuous and bounded on a finite
rectangle. The signed-measure integrands are bounded on the support of the
finite Jordan measures. Green identities have integrable φ or traces times
bounded C¹ coefficients. All these integrals are genuine finite integrals.
Boundary traces need only be integrable; they need not be continuous.

The note's out-of-regime example is correct: for T=1, η=x and
H(x,p)=p²/2+W(x), W(x)=1/x for x>0 and W(0)=0, L=v²/2-W,
FjAlong=0 and FmAlong=-1/x in Ω. The volume integrand x-1/x
is not integrable and Lean returns 0. This H violates the source standing
regularity. This example refutes an unrestricted source interpretation,
which the present note explicitly disclaims; it does not contradict its
actual Statement. In such cases signed integrals can also fall back
componentwise to zero, as the linked signed-integral definition specifies.
For T≤0 there is likewise no assertion that the total predicate is a BV
solution on a nondegenerate source rectangle.

The source test class is nonempty: φ⁰ is admissible, since
φ⁰_x=((T-t)/T)m₀+(t/T)m_T is positive on Ω̄. Thus the universal test
condition is not vacuous in the paper's setting.

An explicit nonvacuity check for the whole predicate is T=1, m₀=m_T=1,
H(x,p)=p²/2+x, φ(t,x)=x, μt=0, μx=Lebesgue measure restricted to Ω,
φL=0, φR=1. These data satisfy the Hamiltonian and density assumptions
and the Green identities. For any admissible η, write a=η_t and b=η_x>0.
The Minty residual reduces to

    ∫Ω [a²/(2b) + a²/(2b²) + (η-x)(b-1)].

For each t, the last term integrates to
½[(η(t,x)-x)²]₀¹=0, because the boundary values are 0,1. The first two
terms are nonnegative. This is an independent mathematical witness sketch,
not a claimed compiled Lean proof or a use of the existence theorem being
formalized.

No compact-support condition on a restricted measure is mistaken for
C_c(Ω): compactly supported tests enter the equivalence proof only with
support contained in Ω; the actual Green fields quantify over all ambient
C¹ functions as the source does. There is no identification of (L∞)* with
L¹, no omitted target-space structure, and no inference of weak compactness
from an L¹ bound. This is the actual weak-solution definition, not an
existence theorem replaced by a weaker auxiliary target. There are no
theorem constants whose permitted dependence must be checked; the
existential measures and traces depend on φ and the fixed data, not η.
The coordinate and measure formulation is readable in ordinary BV
terminology and serves this one-dimensional planning problem directly.

## Mechanical warnings and scope of verification

Ran `python3 tools/mfg.py coherence` without `--write`. It completed with
686 notes and six problems, exit code 1. It emitted no nullary-Prop or other
semantic warning for `IsWeakSolution` or the other three audited notes.
The relevant problem is that
`book/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Weak-Solution.tex` does not
match its note. The other three target book fragments also differ, the
built book edition is stale, and `docs/ledger.csv` is stale. These generated
output problems are not a successful coherence gate and remain unmodified;
the present comparison is of the requested note and Lean, not the old book.

The three warnings were unrelated proof/task mismatches for
`GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and
`GPSM16-Lemma-Parameters`. The tool also reported 331 upstream declarations
without notes. None supplies a hidden mathematical assumption here. A
manual closure inspection finds no project-defined nullary Prop. No build,
audit-recording command, or git write was run. No other panel comparison or
seeded expected-verdict fixture was consulted.

Verdict: PASS

The note accurately discloses the total predicate, and on the source's
standing domain its body, witnesses, traces, test quantifier, and full Minty
inequality characterize Definition 1.4. The generated-book and ledger
drift is a separate unresolved coherence issue.
