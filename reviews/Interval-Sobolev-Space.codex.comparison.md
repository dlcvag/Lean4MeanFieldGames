# Fidelity comparison: Interval-Sobolev-Space

## Source premises recorded before reading Lean

Source checked: `literature/books/foundations/Brezis2011.pdf`, printed pp. 202–204 (PDF pages 217–219), §8.2, definition, Notation, Proposition 8.1 and its proof. The bibliography key `brezisFunctionalAnalysisSobolev2010` names this 2011 book.

The standing domain is an open interval I=(a,b), possibly unbounded. Scalars and functions are real and integration is Lebesgue integration. For each exponent 1 ≤ p ≤ ∞, and every u in Lᵖ(I), membership in W¹ᵖ(I) means that there exists g in Lᵖ(I) such that for every φ in C¹_c(I), ∫I uφ′ = −∫I gφ. The witness g may depend on u (and I,p), but not on φ; it is unique almost everywhere (footnote 2, citing Corollary 4.24). Lᵖ elements are equivalence classes modulo almost-everywhere equality. A test has compact support contained in the open domain; extension by zero is legitimate for tests, not generally for Sobolev functions.

The W¹ᵖ norm is ‖u‖p+‖u′‖p. H¹ means W¹² as a vector space, equipped with inner product ∫I(uv+u′v′) and norm sqrt(‖u‖₂²+‖u′‖₂²). These formulas quantify over every u,v in H¹. Proposition 8.1 asserts Banach completeness for every 1 ≤ p ≤ ∞, separability for 1 ≤ p < ∞, reflexivity only for 1 < p < ∞, and that H¹ is a separable Hilbert space. Its graph identification on p. 204 is u ↦ (u,u′); the graph is closed by passing the weak identity to Lᵖ limits. No boundary condition, bounded-domain hypothesis, or arbitrary additional regularity is imposed. There is no uniform existential constant in the requested results.

Process disclosure: I read the notes to locate their citations before reconstructing these source premises. This does not meet the requested source-before-note ordering. The reconstruction above was written before opening any of the Lean or challenge files; no other auditor's comparison was read.

Verdict: PASS

The requested definitions and supporting theorems faithfully realize the source, with the disclosed and mathematically valid open-set extension. This is a mathematical verdict; the source-before-note process deviation is disclosed above.

## Source against note and the domain ruling

The source says **open interval**, not arbitrary open set. The notes' final phrase “as in Brezis” should be read with this correction; it is not literally the source's domain. The definition note explicitly discloses this difference in its Fidelity bullets, and both Statements explicitly quantify over open sets. R4 in `pending_decisions.md` asks for openness and rejects arbitrary-set carriers; `docs/SPEC_CHANGES.md`, entry of 2 December 2026, explicitly records the implementation as `Opens ℝ`. Independently, plan.md §14 explicitly allows Sobolev spaces on open Euclidean subsets. I classify the open-set extension under that rule, rather than claiming Brezis stated it. The 4 December entry records moving these definitions into Spec without changing their bodies.

Proof sketch validating the extension: for any open I, every compactly supported C¹ test on I extends by zero to a global C¹ function, and restriction gives the converse. The support lies a positive distance locally from the complement, so there is no derivative jump on extending a test. For p ≥ 1, Lᵖ functions are locally integrable and their products with these bounded compactly supported tests and derivatives are integrable (Hölder, including p=1 and p=∞). The weak identity is an intersection of kernels of continuous linear functionals on Lᵖ×Lᵖ, hence closed. Uniqueness is local: the difference of two derivatives annihilates every smooth compact test; the fundamental lemma on open sets makes it zero almost everywhere. Neither connectedness nor finite measure is needed. At p=2, the closed graph in L²×₂L² is a Hilbert space, and is separable since this ambient metric space is separable. The identity between the two graph realizations is bicontinuous because sqrt(A²+B²) ≤ A+B ≤ sqrt(2)sqrt(A²+B²). This preserves both coordinates. Thus the extension is true, remains concrete one-dimensional calculus, and provides a common space for the interval completeness and Hilbert-space applications the notes identify.

## Mechanical check and scope of verification

Ran `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` in this worktree: exit 0, “coherence: 1041 notes, 0 problems”. No warning concerned either requested note or any zero-argument Prop in their closure. The five emitted warnings concern open tasks for FGU/GPSM notes, not these statements; the aggregate upstream-coverage message is not a hypothesis warning. I also inspected the actual definition bodies: no hidden fixed proposition is assumed. This was a source/signature/definition audit, not a new build or kernel replay. No audit, approve, review, recording command, write-mode git command, other comparison, or seeded fixture was used.

## Binder and bundled-hypothesis inventory

Names are relative to `AnalysisBase.Sobolev.Interval`. Each repeated signature binder is listed under its declaration. Implicit braces do not change universal quantification. `Fact` wraps the stated exponent inequality, not an extra condition. Fields below expand the project bundles used in these signatures; proof fields establish structure rather than assume a theorem.

| Binder or hypothesis | Classification |
|---|---|
| `C1Test` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `instCoeFunC1Test` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `C1Test.mk` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `C1Test.mk` — toFun : ℝ → ℝ | source |
| `C1Test.mk` — contDiff : ContDiff ℝ 1 toFun | source |
| `C1Test.mk` — hasCompactSupport : HasCompactSupport toFun | source |
| `C1Test.mk` — tsupport_subset : tsupport toFun ⊆ I | source |
| `C1Test.toFun` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `C1Test.toFun` — self : C1Test I | source |
| `HasWeakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `HasWeakDeriv` — u : ℝ → ℝ | source |
| `HasWeakDeriv` — g : ℝ → ℝ | source |
| `Ambient` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `Ambient` — p : ℝ≥0∞ (ambient exists outside the Sobolev range too) | typing |
| `weakDerivGraph` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `weakDerivGraph` — p : ℝ≥0∞ | source |
| `weakDerivGraph` — [Fact (1 ≤ p)] | source |
| `W1p` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `W1p` — p : ℝ≥0∞ | source |
| `W1p` — [Fact (1 ≤ p)] | source |
| `testPairing` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `testPairing` — p : ℝ≥0∞ | source |
| `testPairing` — [Fact (1 ≤ p)] | source |
| `testPairing` — ψ : ℝ → ℝ | source |
| `testPairing` — hψ_cont : Continuous ψ | source |
| `testPairing` — hψ_supp : HasCompactSupport ψ | source |
| `value` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `value` — p : ℝ≥0∞ | source |
| `value` — [Fact (1 ≤ p)] | source |
| `weakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `weakDeriv` — p : ℝ≥0∞ | source |
| `weakDeriv` — [Fact (1 ≤ p)] | source |
| `value_injective` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `value_injective` — p : ℝ≥0∞ | source |
| `value_injective` — [Fact (1 ≤ p)] | source |
| `ofWeakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `ofWeakDeriv` — p : ℝ≥0∞ | source |
| `ofWeakDeriv` — [Fact (1 ≤ p)] | source |
| `ofWeakDeriv` — u : ℝ → ℝ | source |
| `ofWeakDeriv` — g : ℝ → ℝ | source |
| `ofWeakDeriv` — hu : MemLp u p (volume.restrict I) | source |
| `ofWeakDeriv` — hg : MemLp g p (volume.restrict I) | source |
| `ofWeakDeriv` — h : HasWeakDeriv I u g | source |
| `value_ofWeakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `value_ofWeakDeriv` — p : ℝ≥0∞ | source |
| `value_ofWeakDeriv` — [Fact (1 ≤ p)] | source |
| `value_ofWeakDeriv` — u : ℝ → ℝ | source |
| `value_ofWeakDeriv` — g : ℝ → ℝ | source |
| `value_ofWeakDeriv` — hu : MemLp u p (volume.restrict I) | source |
| `value_ofWeakDeriv` — hg : MemLp g p (volume.restrict I) | source |
| `value_ofWeakDeriv` — h : HasWeakDeriv I u g | source |
| `weakDeriv_ofWeakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `weakDeriv_ofWeakDeriv` — p : ℝ≥0∞ | source |
| `weakDeriv_ofWeakDeriv` — [Fact (1 ≤ p)] | source |
| `weakDeriv_ofWeakDeriv` — u : ℝ → ℝ | source |
| `weakDeriv_ofWeakDeriv` — g : ℝ → ℝ | source |
| `weakDeriv_ofWeakDeriv` — hu : MemLp u p (volume.restrict I) | source |
| `weakDeriv_ofWeakDeriv` — hg : MemLp g p (volume.restrict I) | source |
| `weakDeriv_ofWeakDeriv` — h : HasWeakDeriv I u g | source |
| `HasWeakDeriv.integrableOn_mul` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `HasWeakDeriv.integrableOn_mul` — u : ℝ → ℝ | source |
| `HasWeakDeriv.integrableOn_mul` — g : ℝ → ℝ | source |
| `HasWeakDeriv.integrableOn_mul` — h : HasWeakDeriv I u g | source |
| `HasWeakDeriv.integrableOn_mul` — φ : ℝ → ℝ | source |
| `HasWeakDeriv.integrableOn_mul` — hφ : ContDiff ℝ 1 φ | source |
| `HasWeakDeriv.integrableOn_mul` — hφ_supp : HasCompactSupport φ | source |
| `HasWeakDeriv.integrableOn_mul` — hφ_sub : tsupport φ ⊆ I | source |
| `hasWeakDeriv_congr` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `hasWeakDeriv_congr` — u₁ : ℝ → ℝ | standing |
| `hasWeakDeriv_congr` — u₂ : ℝ → ℝ | standing |
| `hasWeakDeriv_congr` — g₁ : ℝ → ℝ | standing |
| `hasWeakDeriv_congr` — g₂ : ℝ → ℝ | standing |
| `hasWeakDeriv_congr` — hu : u₁ =ᵐ[volume.restrict I] u₂ | standing |
| `hasWeakDeriv_congr` — hg : g₁ =ᵐ[volume.restrict I] g₂ | standing |
| `hasWeakDeriv_Ioo_iff` — a : ℝ | source |
| `hasWeakDeriv_Ioo_iff` — b : ℝ | source |
| `hasWeakDeriv_Ioo_iff` — hab : a ≤ b (includes empty interval) | ruled (plan.md section 14; endpoint encoding and empty-case proof below) |
| `hasWeakDeriv_Ioo_iff` — p : ℝ≥0∞ | source |
| `hasWeakDeriv_Ioo_iff` — hp : 1 ≤ p | source |
| `hasWeakDeriv_Ioo_iff` — u : ℝ → ℝ | source |
| `hasWeakDeriv_Ioo_iff` — g : ℝ → ℝ | source |
| `hasWeakDeriv_Ioo_iff` — hu : MemLp u p (volume.restrict (Ioo a b)) | source |
| `hasWeakDeriv_Ioo_iff` — hg : MemLp g p (volume.restrict (Ioo a b)) | source |
| `HasWeakDeriv.unique` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `HasWeakDeriv.unique` — u : ℝ → ℝ | source |
| `HasWeakDeriv.unique` — g₁ : ℝ → ℝ | source |
| `HasWeakDeriv.unique` — g₂ : ℝ → ℝ | source |
| `HasWeakDeriv.unique` — h₁ : HasWeakDeriv I u g₁ | source |
| `HasWeakDeriv.unique` — h₂ : HasWeakDeriv I u g₂ | source |
| `norm_eq` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `norm_eq` — p : ℝ≥0∞ | source |
| `norm_eq` — [Fact (1 ≤ p)] | source |
| `norm_eq` — u : W1p I p | source |
| `mem_weakDerivGraph_iff` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `mem_weakDerivGraph_iff` — p : ℝ≥0∞ | source |
| `mem_weakDerivGraph_iff` — [Fact (1 ≤ p)] | source |
| `mem_weakDerivGraph_iff` — u : Ambient I p | source |
| `hasWeakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `hasWeakDeriv` — p : ℝ≥0∞ | source |
| `hasWeakDeriv` — [Fact (1 ≤ p)] | source |
| `hasWeakDeriv` — u : W1p I p | source |
| `H1Ambient` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `h1Graph` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.value` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.weakDeriv` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.equivW1p` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `C1Test` field `toFun : ℝ → ℝ` | source |
| `C1Test` field `contDiff : ContDiff ℝ 1 toFun` | source |
| `C1Test` field `hasCompactSupport : HasCompactSupport toFun` | source |
| `C1Test` field `tsupport_subset : tsupport toFun ⊆ I` | source |
| `HasWeakDeriv` conjunct `LocallyIntegrableOn u I volume` | ruled (plan.md section 14; local distributional relation justified below) |
| `HasWeakDeriv` conjunct `LocallyIntegrableOn g I volume` | ruled (plan.md section 14; local distributional relation justified below) |
| `HasWeakDeriv` universal `φ : ℝ → ℝ` | source |
| `HasWeakDeriv` premise `ContDiff ℝ 1 φ` | source |
| `HasWeakDeriv` premise `HasCompactSupport φ` | source |
| `HasWeakDeriv` premise `tsupport φ ⊆ I` | source |
| `HasWeakDeriv` identity `∫I uφ′ = −∫I gφ` | source |
| `weakDerivGraph` universal test index `φ : C1Test I` | source |
| Graph carrier coordinate `u : Lp ℝ p (volume.restrict I)` | source |
| Graph carrier coordinate `g : Lp ℝ p (volume.restrict I)` | source |
| Graph membership: every test-pairing sum is zero | source |
| Graph submodule proof `zero_mem` | typing |
| Graph submodule proof `add_mem` (all graph members x,y) | typing |
| Graph submodule proof `smul_mem` (all real scalars c and members x) | typing |
| `W1p`/`H1` element field `val` (ambient pair) | source |
| `W1p`/`H1` element field `property` (membership in the graph) | source |
| `H1.equivW1p.toFun`, argument `u : H1 I` | source |
| `H1.equivW1p.invFun`, argument `v : W1p I 2` | source |
| `H1.equivW1p.left_inv`, argument `u : H1 I` | typing |
| `H1.equivW1p.right_inv`, argument `v : W1p I 2` | typing |
| `H1.equivW1p.map_add'`, argument `u : H1 I` | typing |
| `H1.equivW1p.map_add'`, argument `v : H1 I` | typing |
| `H1.equivW1p.map_smul'`, argument `c : ℝ` | typing |
| `H1.equivW1p.map_smul'`, argument `u : H1 I` | typing |
| `H1.equivW1p.continuous_toFun` | typing |
| `H1.equivW1p.continuous_invFun` | typing |
| Local continuous linear maps: `toFun` field | typing |
| Local continuous linear maps: `map_add` field, universal input x | typing |
| Local continuous linear maps: `map_add` field, universal input y | typing |
| Local continuous linear maps: `map_smul` field, universal real scalar c | typing |
| Local continuous linear maps: `map_smul` field, universal input x | typing |
| Local continuous linear maps: `cont` field | typing |
| Restricted Lebesgue measure and real scalar/target conventions | standing |
| `hasWeakDeriv_Ioo_iff` conclusion: φ : ℝ → ℝ | source |
| `hasWeakDeriv_Ioo_iff` conclusion: ContDiff ℝ 1 φ | source |
| `hasWeakDeriv_Ioo_iff` conclusion: HasCompactSupport φ | source |
| `hasWeakDeriv_Ioo_iff` conclusion: tsupport φ ⊆ Ioo a b | source |
| `value_injective` unfolded: u : W1p I p | source |
| `value_injective` unfolded: v : W1p I p | source |
| `value_injective` unfolded: value u = value v | source |
| `testPairing` application: u : Lp ℝ p (volume.restrict I) | source |
| `value` application: u : W1p I p | source |
| `weakDeriv` application: u : W1p I p | source |
| `H1.value` application: u : H1 I | source |
| `H1.weakDeriv` application: u : H1 I | source |
| Integral variable x : ℝ, integrated against restricted Lebesgue measure | standing |

The conclusion of `hasWeakDeriv_Ioo_iff` additionally universally binds φ and its three test conditions, exactly the four test rows above with I=Ioo a b. `value_injective` unfolds to all u,v in W1p and the premise value u=value v (each is source: uniqueness of the derivative). The norm, membership and projection theorems have no further premises. Application binders of the projection maps are all elements of their displayed domain, and application of `testPairing` takes any Lᵖ class. Numerical exponents 1 and 2 are fixed norm choices, not hidden quantified parameters.

## Definition-by-definition checks

Each row gives separate decisions for body, carrier, representatives, characterization, and arbitrary choices.

| Definition(s) | Body | Carrier/type | Representative independence | Exact characterization | Arbitrary choice |
|---|---|---|---|---|---|
| `C1Test`, `C1Test.mk`, `C1Test.toFun`, `instCoeFunC1Test` | PASS: global C¹ function with compact topological support in I | PASS: actual functions, no quotient | PASS: no representative quotient here | PASS: zero extension/restriction is precisely C¹_c(I) | PASS: fields/projection only |
| `HasWeakDeriv` | PASS: both local-integrability conjuncts and the negative-sign test identity | PASS: locally integrable real functions on I | PASS: `hasWeakDeriv_congr` preserves every conjunct | PASS: distributional derivative relation, not a merely consistent predicate | PASS: no chosen derivative or fallback |
| `testPairing` | PASS: Hölder pairing is ∫I uψ | PASS: real continuous linear functional for p≥1 | PASS: toLp and integrals respect a.e. equality | PASS: `testPairing_apply` identifies the actual integral | PASS: representative choice cannot change its value |
| `Ambient` | PASS: WithLp 1 of two Lᵖ factors | PASS: sum-norm ambient product; p≥1 required only for Sobolev construction | PASS: both factors are a.e. classes | PASS: exactly the intended product | PASS: no selected derivative |
| `weakDerivGraph`, `W1p` | PASS: intersection of weak-test kernels | PASS: submodule, coerced to its subtype for elements | PASS: kernel maps act on classes | PASS: `mem_weakDerivGraph_iff` is an iff and `value_injective` recovers the source's subset of Lᵖ | PASS: no arbitrary existence witness |
| `value`, `weakDeriv` | PASS: first/second continuous projections | PASS: Lᵖ classes | PASS: quotient coordinates | PASS: read the value and its unique weak derivative | PASS: no pointwise derivative selection |
| `ofWeakDeriv` | PASS: pairs the two supplied toLp classes and proves membership | PASS: W1p element for every admissible u,g | PASS: a.e.-equivalent inputs yield the same pair; proof irrelevance removes dependence on hu,hg,h | PASS: constructs every graph element, not only special examples | PASS: supplied witness g is unique as a class |
| `H1Ambient` | PASS: WithLp 2 of two L² factors | PASS: real Hilbert product | PASS: L² quotients | PASS: Euclidean product norm, not sum norm | PASS: no arbitrary choice |
| `h1Graph`, `H1` | PASS: preimage of W1p graph under identity on coordinates | PASS: inherited inner-product subspace | PASS: quotient coordinates | PASS: precisely the same pairs as W1p I 2 | PASS: fixed identity transport |
| `H1.value`, `H1.weakDeriv` | PASS: first/second coordinate projections | PASS: continuous linear maps to L² | PASS: class-level maps | PASS: same function/derivative as W1p | PASS: no arbitrary selection |
| `H1.equivW1p` | PASS: identity on pairs with inverse identity | PASS: continuous linear equivalence, not an asserted isometry | PASS: both maps operate on classes | PASS: onto the whole W1p I 2, preserving both coordinates | PASS: no `Classical.choose` of an unrelated isomorphism |

The local predicate extends the source's Lᵖ definition to locally integrable inputs, a standard concrete distributional setting under §14. This does not enlarge W1p: its two coordinates still lie in Lᵖ, and local integrability then follows automatically. The integrability lemma follows by integrating on compact test support; uniqueness follows from the fundamental lemma. These arguments justify the local generalization without an extra hypothesis on actual Sobolev elements.

`testPairing` allows continuous compactly supported ψ not supported inside I. This is the usual integral functional restricted to I, and is well defined by Hölder because restricted Lebesgue measure is finite on compact sets. The graph itself uses only tests supported inside I. This helper does not change the test class. At p=1 the conjugate is ∞; at p=∞ it is 1. No representation of the dual of L∞ is used.

## Note against Lean and supporting theorem conclusions

`HasWeakDeriv.integrableOn_mul` proves integrability of both products, not merely equality of potentially junk integrals. `hasWeakDeriv_congr` is bidirectional a.e. invariance. `hasWeakDeriv_Ioo_iff` uses MemLp of both functions, p≥1, and a≤b; equality of interval and set integrals follows because endpoints have measure zero. For a=b the domain and interval integral are empty, tests have empty support, and both sides hold. Thus including equality introduces no false endpoint claim. This bridge makes no claim for a reversed oriented interval or arbitrary functions without the MemLp premises.

`HasWeakDeriv.unique` compares two derivatives of the same u and concludes a.e. equality on I, not pointwise equality. `norm_eq` has the exact sum norm. `mem_weakDerivGraph_iff` characterizes both directions; `hasWeakDeriv` specializes it to members. `value_ofWeakDeriv` and `weakDeriv_ofWeakDeriv` identify the prescribed quotient classes, and `value_injective` makes the graph definition equivalent to the source's function-class definition. All p-dependent statements retain p=1 and p=∞; there is no finite-measure or boundedness premise. The requested H1 definitions are also described in the linked H1 theorem note; they have not been replaced by mere names without bodies.

No conclusion introduces a constant that depends on a test or an unmentioned parameter. `ofWeakDeriv` depends on I,p and the given classes u,g; uniqueness makes its derivative class determined by u. The equivalence depends only on I and the fixed choices of norms. All other conclusions are universal equalities, implications or structural properties. These are the source's definitions and their characterization lemmas, not weaker substitutes for an unproved main assertion.

## Vacuity, junk values, readability and traps

For I=(0,1), every admissible exponent admits the zero graph element. Nonzero examples exist: the constant class u=1 with g=0 belongs for every p including ∞; there are also smooth bump functions with nonzero derivatives. These show the graph is not accidentally zero. The empty domain correctly has only the zero Lᵖ class. No extra boundary condition is imposed on u: compact support belongs to tests alone.

The `deriv` used here is always applied to a C¹ test, so it is an actual derivative everywhere. Compactness plus local integrability (or Hölder on Lᵖ) prevents junk test integrals. There is no division in the public formulas. Point evaluation of an Lᵖ class may use a chosen representative, but the results involve only class equality or a.e.-invariant integrals. In particular no theorem claims a pointwise continuous representative. The positive test-support inclusion blocks the restricted-measure support trap. Real scalars avoid vector target omissions; no L¹ weak subsequence or L∞ dual representation is asserted. Standard mathematical translations of every binder are given above; this is a readable concrete one-dimensional space.

No mathematical counterexample was found. The source-domain wording caveat and process limitation are recorded explicitly rather than hidden by the PASS verdict.

## Form validation

The prescribed main-checkout command `python3 'tools/mfg.py' audit-form` was run from this worktree on both comparison paths and reported “the form is right (PASS)” for each. This checks report form, not the procedural limitation disclosed above.
