# Fidelity comparison: Interval-H1-Hilbert-Space

## Source premises recorded before reading Lean

Source checked: `literature/books/foundations/Brezis2011.pdf`, printed pp. 202–204 (PDF pages 217–219), §8.2, definition, Notation, Proposition 8.1 and its proof. The bibliography key `brezisFunctionalAnalysisSobolev2010` names this 2011 book.

The standing domain is an open interval I=(a,b), possibly unbounded. Scalars and functions are real and integration is Lebesgue integration. For each exponent 1 ≤ p ≤ ∞, and every u in Lᵖ(I), membership in W¹ᵖ(I) means that there exists g in Lᵖ(I) such that for every φ in C¹_c(I), ∫I uφ′ = −∫I gφ. The witness g may depend on u (and I,p), but not on φ; it is unique almost everywhere (footnote 2, citing Corollary 4.24). Lᵖ elements are equivalence classes modulo almost-everywhere equality. A test has compact support contained in the open domain; extension by zero is legitimate for tests, not generally for Sobolev functions.

The W¹ᵖ norm is ‖u‖p+‖u′‖p. H¹ means W¹² as a vector space, equipped with inner product ∫I(uv+u′v′) and norm sqrt(‖u‖₂²+‖u′‖₂²). These formulas quantify over every u,v in H¹. Proposition 8.1 asserts Banach completeness for every 1 ≤ p ≤ ∞, separability for 1 ≤ p < ∞, reflexivity only for 1 < p < ∞, and that H¹ is a separable Hilbert space. Its graph identification on p. 204 is u ↦ (u,u′); the graph is closed by passing the weak identity to Lᵖ limits. No boundary condition, bounded-domain hypothesis, or arbitrary additional regularity is imposed. There is no uniform existential constant in the requested results.

Process disclosure: I read the notes to locate their citations before reconstructing these source premises. This does not meet the requested source-before-note ordering. The reconstruction above was written before opening any of the Lean or challenge files; no other auditor's comparison was read.

Verdict: PASS

All seven targets express the advertised Hilbert-space result and formulas, using the intended weak-derivative graph. This is a mathematical verdict; the source-before-note process deviation is disclosed above.

## Source against note and the domain ruling

The source says **open interval**, not arbitrary open set. The notes' final phrase “as in Brezis” should be read with this correction; it is not literally the source's domain. The definition note explicitly discloses this difference in its Fidelity bullets, and both Statements explicitly quantify over open sets. R4 in `pending_decisions.md` asks for openness and rejects arbitrary-set carriers; `docs/SPEC_CHANGES.md`, entry of 2 December 2026, explicitly records the implementation as `Opens ℝ`. Independently, plan.md §14 explicitly allows Sobolev spaces on open Euclidean subsets. I classify the open-set extension under that rule, rather than claiming Brezis stated it. The 4 December entry records moving these definitions into Spec without changing their bodies.

Proof sketch validating the extension: for any open I, every compactly supported C¹ test on I extends by zero to a global C¹ function, and restriction gives the converse. The support lies a positive distance locally from the complement, so there is no derivative jump on extending a test. For p ≥ 1, Lᵖ functions are locally integrable and their products with these bounded compactly supported tests and derivatives are integrable (Hölder, including p=1 and p=∞). The weak identity is an intersection of kernels of continuous linear functionals on Lᵖ×Lᵖ, hence closed. Uniqueness is local: the difference of two derivatives annihilates every smooth compact test; the fundamental lemma on open sets makes it zero almost everywhere. Neither connectedness nor finite measure is needed. At p=2, the closed graph in L²×₂L² is a Hilbert space, and is separable since this ambient metric space is separable. The identity between the two graph realizations is bicontinuous because sqrt(A²+B²) ≤ A+B ≤ sqrt(2)sqrt(A²+B²). This preserves both coordinates. Thus the extension is true, remains concrete one-dimensional calculus, and provides a common space for the interval completeness and Hilbert-space applications the notes identify.

## Mechanical check and scope of verification

Ran `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` in this worktree: exit 0, “coherence: 1041 notes, 0 problems”. No warning concerned either requested note or any zero-argument Prop in their closure. The five emitted warnings concern open tasks for FGU/GPSM notes, not these statements; the aggregate upstream-coverage message is not a hypothesis warning. I also inspected the actual definition bodies: no hidden fixed proposition is assumed. This was a source/signature/definition audit, not a new build or kernel replay. No audit, approve, review, recording command, write-mode git command, other comparison, or seeded fixture was used.

## Binder and bundled-hypothesis inventory

Names are relative to `AnalysisBase.Sobolev.Interval`. The table applies separately to the production and challenge copies of each target; their binder lists are identical. The subsequent rows expand the definitions reached by those targets, including the test bundle and equivalence fields.

| Binder or hypothesis | Classification |
|---|---|
| `h1Graph_isClosed` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `h1_complete` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `h1_separableSpace` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.norm_eq` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.norm_eq` — u : H1 I | source |
| `H1.value_equivW1p` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.value_equivW1p` — u : H1 I | source |
| `H1.weakDeriv_equivW1p` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.weakDeriv_equivW1p` — u : H1 I | source |
| `H1.inner_eq` — I : Opens ℝ (carrier and its openness) | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.inner_eq` — u : H1 I | source |
| `H1.inner_eq` — v : H1 I | source |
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
| `weakDerivGraph` exponent specialized to p=2, `Fact (1 ≤ 2)` | typing |
| `testPairing` conjugate exponent specialized to 2, lower-bound instance | typing |
| `testPairing` test input ψ, its continuity and compact support, supplied by C1Test and its derivative | source |
| `H1Ambient`, `h1Graph`, `H1`, projections and equivalence domain `I : Opens ℝ` | ruled (plan.md section 14; docs/SPEC_CHANGES.md, 2 December 2026) |
| `H1.value` and `H1.weakDeriv` application input `u : H1 I` | source |
| Ambient coordinate input to graph predicate `(u,g) : L²(I) ×₂ L²(I)` | source |
| Integral dummy variable `x : ℝ`, measure restricted to I | standing |

`HasWeakDeriv` is not an additional premise of these theorems; its rows explain the graph's characterization. All graph membership proofs establish precisely the displayed weak identity. No target assumes completeness, separability, closedness, or a desired formula as a hidden field. The inherited inner-product/norm structure comes from the ambient L² product, not from the theorem under audit.

## Target-by-target comparison

| Target | Source and note against actual Lean conclusion |
|---|---|
| `h1Graph_isClosed` | Closedness of the whole weak-derivative graph in the Hilbert product. Only I is quantified; no closed-graph premise. Follows by continuity of each weak-test functional. |
| `h1_complete` | `CompleteSpace (H1 I)` is the conclusion. In production it is an instance; in the challenge it is a theorem of exactly the same type. Alongside the already inherited real inner product this is genuine Hilbert completeness. |
| `h1_separableSpace` | Separability of all H1 I, with only I bound. No countability or separability premise is smuggled into the signature. Restricted Lebesgue L² is separable even on unbounded open sets. |
| `H1.norm_eq` | For every u, exactly sqrt(‖value u‖²+‖weakDeriv u‖²). This is the Hilbert norm, not the W1p sum norm. |
| `H1.inner_eq` | For every u,v, a conjunction of genuine integrability and the integral inner-product identity. The integrand and domain agree with the note and source. |
| `H1.value_equivW1p` | Equality of L² function classes for every u under the specific canonical continuous linear equivalence. |
| `H1.weakDeriv_equivW1p` | Equality of L² derivative classes under that same equivalence, for every u. |

The challenge imports Mathlib and the Spec module only. I inspected all seven challenge signatures against `IntervalBanach.lean`; they match, and the Spec definitions are the same names used by production. The challenge's admitted proof bodies are the intended targets, not imported solutions. There is no public equality of the two norms: only topological linear isomorphism, which is correct. The equivalence is actually constructed in Spec with inverse and continuity proofs; the last two targets are its coordinate compatibility laws rather than a substitute for constructing it.

## Separate definition checks

- Body: PASS. `H1Ambient` is WithLp 2 of L²×L²; `h1Graph` pulls back the intersection of weak-test kernels along the identity on coordinates. The projections are first and second coordinates. `H1.equivW1p` changes only the product norm wrapper.
- Carrier/type: PASS. H1 elements are graph members in the real Hilbert product, not arbitrary pairs and not merely functions with an unexplained norm. W1p I 2 is the same graph with its sum norm.
- Representative independence: PASS. Coordinates are L² a.e. classes; weak-test pairings and the inner-product integral are invariant under a.e. changes of all four functions. The equivalence acts on these classes.
- Characterization: PASS. The graph tests use precisely global C¹ functions compactly supported inside I. By zero extension this is C¹_c(I). The identity is ∫uφ′+∫gφ=0, equivalent to the source's negative-sign equation. The inspected `mem_weakDerivGraph_iff` and weak-derivative uniqueness establish the equivalence with the source's space of function classes.
- Arbitrary choice: PASS. No derivative is picked by `Classical.choose`; it is the second coordinate and is unique as a class. L² coercions can choose representatives, but every asserted value is class-level or a.e.-invariant. The equivalence is the fixed coordinate identity, not an arbitrary Hilbert-space isomorphism.

## Witness dependence, vacuity, junk values and traps

There are no existential analytic constants in these seven targets. A countable dense subset implicit in separability may depend on I, as the source permits. Completeness quantifies over all Cauchy objects in the fixed space, with no uniform choice across domains required. The equivalence depends only on I and the two fixed norms, not on u or v beyond application. Neither coordinate identity depends on a test function.

For I=(0,1), u=1 with derivative 0 is a nonzero H1 element. Smooth compactly supported functions give elements with nonzero derivatives. Thus this is not vacuous or an accidentally zero space. For I empty the space is legitimately zero, complete and separable. Boundedness and connectedness are unnecessary for these results, as proved above.

Cauchy–Schwarz makes both L² products integrable; `inner_eq` states integrability explicitly, and its proof uses the two genuine L² integrability facts before adding their integrals. The square-root radicand is a sum of nonnegative squares. Tests are C¹, so `deriv` does not default to zero. There is no division and no weak-derivative junk fallback. Compact support and `tsupport_subset` are both required. Compact support is never imposed on the Sobolev functions themselves, so no H¹₀ boundary restriction is introduced. The proof uses neither (L∞)*=L¹ nor an L¹ weak compactness assertion; the target is explicitly real-valued.

All source claims in the H1 part of Proposition 8.1 are represented: a real inner-product space with completeness, separability and the prescribed formulas. The package does not replace Hilbert completeness by mere graph membership or an abstract unexplained structure. The note is readable as standard mathematics. Its phrase “as in Brezis” for an arbitrary open set is imprecise, but the Statement openly states the valid generalization and §14 supplies its independent ruling. No mathematical counterexample was found.

## Form validation

The prescribed main-checkout command `python3 'tools/mfg.py' audit-form` was run from this worktree on both comparison paths and reported “the form is right (PASS)” for each. This checks report form, not the procedural limitation disclosed above.
