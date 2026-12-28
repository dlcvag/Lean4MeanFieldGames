# Fresh independent Codex fidelity comparison

Audit date: 2026-11-23. This report replaces prior text without reading it. The source-premises section below was written to this comparison file before opening any of the eight target notes (including metadata), challenge files, or production Lean. Source locations were supplied externally. No existing comparison or audit fixture was consulted. Rules read: plan.md sections 7 and 14.

## Source premises recorded first

Source: Brezis (2011), local literature/books/foundations/Brezis2011.pdf, bibliography key brezisFunctionalAnalysisSobolev2010, Proposition 4.17 and its accompanying definition, printed pp. 105-106 (PDF pp. 120-121), and Remark 9 on p. 106. Let f:R^N -> R be ANY function; measurability or integrability is not assumed. Use Euclidean topology and Lebesgue almost everywhere. Let omega be the union of all open omega_i on which f=0 almost everywhere. Proposition: f=0 almost everywhere on omega. Definition: essential support is the complement of this omega. The proof uses a countable base to reduce the arbitrary union to countably many null exceptions.

Remark 9(a): if f_1=f_2 almost everywhere then their essential supports are exactly equal, not just equal modulo a null set. Thus the definition is intrinsic to L^p classes. Remark 9(b): for continuous f it equals ordinary topological support (closure of the nonzero set). The carrier is a closed subset of Euclidean space, not a selected representative. No arbitrary choice enters. The essential support is characterized as the smallest closed set outside which f vanishes almost everywhere. It is not ordinary topological support of an arbitrary representative: chi_Q on R is zero almost everywhere and must have empty essential support.

## Source, note, challenge, and production comparison

After the source premises were recorded, inspected vault/AnalysisBase/Lp/Essential-Support.md, Challenges/AnalysisBase/Lp/ConvolutionSupport.lean:40, and lean/AnalysisBase/Lp/ConvolutionSupport.lean:132-173. The generated signature, independent challenge, and actual production target coincide. Author metadata is antigravity, so this is an independent OpenAI-family audit.

The note retains Brezis's complete domain R^d and his absence of measurability assumptions on f. It identifies the zero-open union and asserts all four displayed conclusions, with exact set equality in the characterization. Its only input generalization is replacing the real codomain by a type with a distinguished zero. That is both disclosed and valid: the argument only distinguishes f(x)=0 from f(x)≠0, making the result reusable for scalar, vector, and other zero-valued functions without unnecessary topological or norm assumptions on the target (plan.md section 14).

The extra measure-support equality is also explicitly disclosed as an encoding the book does not print. It is a characterization of the same source definition, not an unrelated claimed source theorem: the open zero sets are exactly the open null sets of the restricted measure. The four conjuncts give the original Proposition 4.17 and definition, plus this faithful characterization and its immediate closedness/complement statements. No separate project-lemma status is needed to express an equivalent canonical representation of the source's defined support. The note does not assert the stronger false equality with ordinary pointwise topological support for arbitrary representatives.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter u_1 | typing | Codomain universe bookkeeping. |
| d : ℕ | source | Finite Euclidean ambient dimension; d=0 is the harmless one-point case of the same argument. |
| E : Type u_1 | ruled | Codomain generalization under plan.md section 14; the proof below uses only equality with zero and serves vector-valued essential support. |
| [Zero E] | ruled | Exactly the distinguished value needed to define vanishing for that section 14 generalization; no topology, measurability, norm, or completeness of E is assumed. |
| f : EuclideanSpace ℝ (Fin d) → E | source | An arbitrary function, with the codomain change separately classified above. No measurable or integrable hypothesis is hidden here. |
| U : Set (EuclideanSpace ℝ (Fin d)) in the sUnion family | source | Every open set of vanishing in the source's family, not a preselected countable subfamily. |
| IsOpen U in the family predicate | source | Exactly the source's openness restriction on members of the union. |
| f =ᵐ[volume.restrict U] 0 in the family predicate | source | Source almost-everywhere vanishing on U for Lebesgue measure. |
| volume on EuclideanSpace ℝ (Fin d) | standing | Source Euclidean Lebesgue measure and its usual topology. |
| x in Function.support f and in measure-support neighborhoods | typing | Bound point variable; support means f(x)≠0 and neighborhoods are those of x. |

The statement contains no project-defined structure or predicate bundle. In particular `Zero E` only provides the designated element and does not conceal an analytic assumption. The family predicates are recorded separately so that their openness and a.e. clauses cannot be overlooked.

## Own proof sketch and the five definition verdicts

Let S={x:f(x)≠0} and nu=volume restricted to S. For any open U, U is measurable, so nu(U)=volume(U∩S), whether or not S is measurable. This is zero exactly when f vanishes a.e. on U. Thus the complement of the support of nu, namely the union of all open nu-null sets, is precisely omega. Euclidean second countability gives a countable subunion for this open union; countable subadditivity shows nu(omega)=0. It follows that f=0 almost everywhere on omega, that supp(nu)=omega^c is closed, and that f=0 almost everywhere outside supp(nu). The proof uses no operation on E besides its distinguished zero. This is the requested own proof of the section 14 generalization and the encoding equivalence.

- Body: PASS. `Function.support f` is the nonzero set, while `(volume.restrict (Function.support f)).support` is MEASURE support. Mathlib/MeasureTheory/Measure/Support.lean:59 defines the latter via positive measure in every neighborhood; its `compl_support_eq_sUnion` gives exactly the open-null-union complement. The distinction prevents the usual chi_Q error.
- Carrier/type: PASS. The output is an actual closed subset of Euclidean space, not an a.e. class of sets or a topology on E. The nonmeasurable restriction is legitimate for this characterization because the test opens U are measurable. Production's `restrict_support_apply_eq_zero_iff` explicitly uses that fact.
- Representative independence: PASS. If f=g almost everywhere, their nonzero sets differ only within the null set {f≠g}. Therefore for each open U, f=0 a.e. on U iff g=0 a.e. on U. Their omega and hence their essential supports are exactly equal, recovering Remark 9(a). No measurable-f hypothesis is needed.
- Characterization: PASS. A closed F with f=0 a.e. on F^c has F^c contained in omega, so omega^c is contained in F; and the first conjunct ensures omega^c itself has the required property. This proves minimality, not just consistency. For continuous real f, any point where f≠0 has a neighborhood on which abs(f) is bounded below by a positive number; nonempty Euclidean open sets have positive volume, giving equality with ordinary topological support as in Remark 9(b).
- Arbitrary choice: PASS. The family of ALL zero open sets is used, and its complement is uniquely fixed. A countable subcover is only a proof device and cannot change the defined set.

## Witnesses, nonvacuity, boundaries, and traps

There is no existential output constant or set witness to choose: all four conclusions refer to the canonically specified omega and measure support, which depend only on f, d, and its distinguished zero. No norm or rate dependence is present. The hypotheses are satisfiable with E=ℝ and f=0 (omega=the whole space, essential support empty), or f=1 (omega empty, essential support the whole space). In d=0, the Euclidean space is a singleton and the same two possibilities apply. On R, f=chi_Q gives empty essential support despite dense ordinary pointwise support, providing a substantive representative-independence check. No Lean witness was compiled.

No integral, derivative, division, exponent endpoint, or totalized zero fallback appears in this statement. A.e. equality on restricted volume means what it says even for nonmeasurable f; the relevant bad set is outer-measure null. No compact-support density claim, false scalar duality, vector completeness inference, or L¹ weak subsequence claim occurs. All source content of Proposition 4.17 is present. Remark 9's properties are mathematical checks of the canonical encoding, not extra premises smuggled into the target.

Mechanical evidence: the root's read-only coherence run gave no target warning and no zero-argument Prop warning. Its exit 1 was solely stale generated book output. This audit performed no fresh build, kernel replay, audit/approval/review recording, or Git write.

Verdict: PASS
