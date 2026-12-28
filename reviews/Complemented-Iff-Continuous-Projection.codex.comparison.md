# Independent codex fidelity comparison: Complemented-Iff-Continuous-Projection

## Source-first reconstruction

Written on 2026-11-23 before opening the note, its Fidelity section, any relevant Lean or challenge, or any previous comparison. Source: `literature/books/foundations/Brezis2011.pdf`, canonical key `brezisFunctionalAnalysisSobolev2010`, printed pp. 38-40 / PDF pp. 53-55; the real-vector-space convention is stated at printed p. 1 / PDF p. 16.

The definition on p. 38 fixes a closed linear subspace G of a Banach space E. A topological complement is a linear subspace L of E which is closed, has G intersect L = {0}, and G + L = E. Every z in E then has a unique decomposition z = x + y with x in G and y in L. The coordinate projections z -> x and z -> y are continuous linear operators. The source explicitly says this projection property could serve as a definition of complementary subspaces. Equivalently, a closed subspace G is complemented if and only if there is a continuous linear map P:E->G fixing every point of G (or an idempotent continuous endomorphism with range G). Its kernel supplies the closed complementary subspace in the reverse direction. The choice of complement/projection can depend on E and G, with no uniqueness asserted.

Theorem 2.12 itself on p. 39 is a different, related formulation: for Banach spaces E and F and an arbitrary surjective continuous linear T:E->F, T admits a continuous linear right inverse S:F->E, meaning T S = identity_F, if and only if ker(T) has a topological complement in E. The proof continues on p. 40: a right inverse yields the complement range(S); from a complement L of ker(T), project any solution of Tx=f onto L. The value is independent of the chosen solution, is linear and continuous, and yields a right inverse. Surjectivity is an explicit source premise. A note claiming to state Theorem 2.12 must account for T, F, surjectivity, and the right-inverse conclusion, rather than silently replacing the theorem with an auxiliary complement/projection characterization.


## Source against note

PASS. The current title, Statement, summary, and Fidelity section explicitly combine the projection characterization on printed pp. 38-39 with the full right-inverse theorem, Theorem 2.12. The source theorem has not been replaced by only the easier projection characterization: F, the arbitrary surjective continuous T, existence of a continuous right inverse, and complementation of ker(T) all appear. The source's Banach-space setting is retained. The note also explicitly requires closedness of both G and its complement; algebraic splitting alone is not substituted for topological splitting.

The two source claims are packaged as a conjunction. The additional inputs needed for the other conjunct do not restrict either claim: for the projection claim alone, take F=E and T=identity; for the right-inverse claim alone, take G={0}. Thus neither theorem is only accessible under an unrelated existence assumption.

## Note against Lean and challenge

PASS. Read `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:225` and `Challenges/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:57`. Their signatures agree, including both complete-space instances, hG, hT, both directions of both equivalences, and the order of the composition `T.comp S = ContinuousLinearMap.id ℝ F`.

`IsCompl G L` is algebraic disjointness and codisjointness in the submodule lattice, equivalent to G intersect L={0} and G+L=E. It is accompanied by `IsClosed L`. The right side of the first equivalence requires idempotence AND range exactly G. The second equivalence requires a continuous linear S:F->E, not just a set-theoretic right inverse and not the left-inverse identity S T=identity_E.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels | typing | Permit arbitrary source Banach-space carriers. |
| `{E : Type*}` | source | The source's domain Banach space. |
| `[NormedAddCommGroup E]` | standing | Normed additive structure in the Banach-space setting of Section 2.4 and the p. 38 definition. |
| `[NormedSpace ℝ E]` | standing | The real-vector-space convention; E is a real normed space. |
| `[CompleteSpace E]` | standing | E is Banach, as in the p. 38 complement definition and the Section 2.4 context. |
| `{F : Type*}` | source | The target space in Theorem 2.12. |
| `[NormedAddCommGroup F]` | standing | The source's normed target in L(E,F). |
| `[NormedSpace ℝ F]` | standing | The real scalar convention for L(E,F). |
| `[CompleteSpace F]` | standing | The Banach target used by the open/bounded-inverse theorem in the p. 40 proof; this is the Section 2.3-2.4 Banach setting. |
| `G : Submodule ℝ E` | source | An arbitrary linear subspace in the p. 38 definition. |
| `hG : IsClosed (G : Set E)` | source | G is explicitly closed in that definition. |
| `T : E →L[ℝ] F` | source | A continuous linear operator T in Theorem 2.12. |
| `hT : Function.Surjective T` | source | The theorem explicitly assumes surjectivity. |
| First existential `L : Submodule ℝ E` | source | A complement of G. |
| First `IsClosed (L : Set E)` | source | Topological, not just algebraic, complementation. |
| First `IsCompl G L` | source | The printed intersection-zero and sum-all-of-E conditions. |
| `P : E →L[ℝ] E` | source | The continuous linear coordinate projection from p. 38. |
| `P.comp P = P` | source | P is a projection, rather than merely a map with the correct range. |
| `LinearMap.range P.toLinearMap = G` | source | Its range is precisely the specified subspace. |
| `S : F →L[ℝ] E` | source | The continuous linear right-inverse witness defined on p. 39. |
| `T.comp S = ContinuousLinearMap.id ℝ F` | source | Exactly the source's right-inverse equation. |
| Second existential `L : Submodule ℝ E` | source | The complement of ker(T), distinct from the complement variable in the first conjunct. |
| Second `IsClosed (L : Set E)` | source | The source requires a closed complement of ker(T). |
| Second `IsCompl (LinearMap.ker T.toLinearMap) L` | source | The algebraic direct-sum condition from Theorem 2.12. |
| Element variables inside surjectivity, range, kernel, and map equalities | typing | Unfolding these standard upstream notions quantifies over exactly their displayed domain/codomain, without additional predicates. |

No project-defined structure or bundle occurs in the statement. In particular, no custom “complement” bundle stores a continuous projection or a right inverse as an undisclosed premise. The upstream `IsCompl` structure has the two fields `disjoint` and `codisjoint`, both explicitly accounted for by the source direct-sum conditions above.

## Definitions, witnesses, and adversarial checks

Definition bodies and carriers: PASS. Inspected upstream `IsCompl` in `Mathlib/Order/Disjoint.lean`: it contains only disjointness and codisjointness. On submodules these give the source's intersection and sum conditions. Continuous-linear-map types include continuity, and their kernel/range are the ordinary algebraic kernel/range on the same normed spaces. The explicit `IsClosed` predicates impose the norm topology; no finite-dimensional or Hilbert-space assumption is hidden.

Characterization: PASS. From G plus closed complement L, the continuous projection is the coordinate projection, with kernel L, idempotence, and range G. Conversely, ker(P) is closed, and z=Pz+(z-Pz) gives a direct-sum decomposition of range(P) and ker(P). For a right inverse S of T, S T is a continuous idempotent with kernel ker(T), yielding the complement range(S). Conversely, T restricted to L is a continuous bijection L->F: its injectivity comes from the zero intersection, and its surjectivity from hT and the sum condition. Closed L is Banach, so the bounded inverse theorem yields the required continuous S. This verifies both implications and explains why the explicit completeness assumptions are substantive.

Representative independence and choice: PASS. No quotient representative enters the statement. If one constructs S by first picking an arbitrary preimage of y, the projection along ker(T) is independent of that preimage because two preimages differ by an element of ker(T). The implemented proof equivalently inverts the bijective restriction T|L. Different complements may give different P and S; the source and Lean assert existence, not uniqueness or a canonical selection.

Witness dependence: PASS. Complement/projection witnesses may depend on E,G. Right-inverse/complement witnesses may depend on E,F,T. The combined signature also carries the other conjunct's data, but no unjustified uniformity is asserted and no pointwise-only choice replaces a single linear map on the whole domain.

Vacuity and edge cases: PASS. For E=F=R, G={0}, T=identity, take L=E and P=0 for the first equivalence, and S=identity, L=E for the second. G=E is also covered, with L={0} and P=identity. Zero-dimensional spaces and infinite-dimensional Banach spaces are not excluded. A zero map onto a nonzero F cannot slip through because hT fails. No assertion that every closed subspace is complemented is made; the equivalences remain meaningful for noncomplemented subspaces.

Junk values and known traps: PASS. The statement contains no `fderiv`, integral, division, `tsum`, or `finrank`. Range and kernel have their ordinary meanings at zero operators. No scalar-duality, L1 subsequence, compact-support, or vector-valued-integral substitution is present. The mathematical assumptions are readable as ordinary Banach-space statements, and the abstraction serves the book result itself under plan.md section 14.

Verdict: PASS


## Independence and mechanical scope

The note records `authored_by: ["antigravity"]`; this comparison is by codex. No earlier comparison or audit verdict was read. Only this comparison file was changed for this note. No build, audit/approve/review/object command, review-record update, commit, or push was performed.

The coordinating auditor supplied the result of a read-only coherence run: no warning specific to the requested notes and no zero-argument `Prop` warning. The global command exited 1 because of a stale generated book edition. It also reported three unrelated GPSM task-status warnings and an aggregate 331 upstream declarations missing notes. Those global findings do not certify these statements and are not silently treated as a clean global gate. This comparison independently inspected the mathematical statements and relevant definitions; it does not claim a fresh compilation or kernel replay. Existing generated “proof checked” labels were treated as status data, not as evidence of source fidelity.

Read-only `mfg.py fingerprint` result for this inspection: `01b0c5a866822d6cb5e17b3de9a029671797cf061febed761dfbc8ecd3ddf863`. No record was made against it. Read-only form validation returned one PASS verdict line and no binder-table problems.
