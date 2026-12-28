# Fidelity comparison: Arrow-Hurwicz-Contraction-Step

Auditor: codex. Date: 2026-11-23.

Source reconstruction (recorded before opening the Lean or challenge; citation-location extraction preceded it): Ekeland–Temam (1999), Chapter VII §1.2, pp. 191–192, (1.34)–(1.35), proof of Proposition 1.2. For a real Hilbert space V, a bounded symmetric A:V→V′, and a fixed coercivity constant α>0 satisfying ⟨Av,v⟩≥α‖v‖² for every v∈V, the source claims that for sufficiently small positive ρ₁ the norm of I−ρ₁S⁻¹A is ≤β<1. S:V→V′ is the canonical Riesz isomorphism. It does not print the sharp explicit interval 0<ρ₁‖A‖<2 as a separate proposition. The implicit constants depend on A, its coercivity and its norm, not on v or an iterate. The source's claim is a genuine operator norm estimate, not merely pointwise strict contraction.

Verdict: PASS

The source's operator-norm contraction estimate is stated with an explicit admissible interval. The extension from a complete Hilbert space to an inner product space is valid without completeness, as the independent polarization argument below shows. It is an honestly identified contraction lemma, not a replacement for the convergence theorem.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe `u_1` | typing | Universe level only. |
| `V : Type u_1` | source | Operator domain. |
| `[NormedAddCommGroup V]` | source | Norm structure of the source space. |
| `[InnerProductSpace ℝ V]` without completeness | ruled | `plan.md` section 14, functional-analysis setting and asking only for the structure the argument uses; proof below establishes this generalization. |
| `A : V →L[ℝ] V` | source | Bounded linear operator after canonical Riesz identification in the source Hilbert case. |
| `α : ℝ` | source | Uniform coercivity constant. |
| `hα : 0 < α` | source | Strict positivity in (1.35). |
| `hA_symm` | source | Symmetry in (1.34). |
| `u : V` in `hA_symm` | source | Every first test vector. |
| `v : V` in `hA_symm` | source | Every second test vector. |
| `hA_coer` | source | Uniform coercivity in (1.35). |
| `v : V` in `hA_coer` | source | Every vector, with the same α. |
| `ρ₁ : ℝ` | source | Positive primal step. |
| `hρ₁ : 0 < ρ₁` | source | Positive step specified in the source. |
| `hρ₁_max : ρ₁ * ‖A‖ < 2` | ruled | `plan.md` section 14 permits the broader explicit range; the source only says sufficiently small, and the proof below verifies the claimed range. |

Source against note: the source supplies a sufficiently-small-step estimate in the proof of Proposition VII.1.2. The note explicitly isolates that estimate and names the contraction role, with no claim that this alone proves convergence. It adds a useful explicit range valid for all such steps. Dropping completeness is a permitted generalization, serving the same operator estimate; the note's Statement says inner product space, while its citation identifies the Hilbert-space argument being refined.

Independent proof of both extensions: on a nonzero space, coercivity and Cauchy–Schwarz imply 0<α≤M=‖A‖. Set T=I−ρA and β=max(|1−ρα|,|1−ρM|). The step conditions imply β<1. For every v, (1−ρM)‖v‖²≤⟨Tv,v⟩≤(1−ρα)‖v‖², so |⟨Tv,v⟩|≤β‖v‖². For unit x,y, symmetry and polarization give |⟨Tx,y⟩|≤β(‖x+y‖²+‖x−y‖²)/4=β. Choosing y=Tx/‖Tx‖ when Tx≠0 proves ‖Tx‖≤β‖x‖; hence ‖T‖≤β<1. This uses neither completeness nor a spectral theorem nor attainment of the supremum. On the zero space, T=0 and the conclusion is immediate.

Note against Lean: the signature and independent challenge agree exactly. The operator norm is the genuine norm of the continuous linear map, and all comparisons are uniform over vectors. α is fixed before the universal vector quantifier. All source symmetry and coercivity conditions are present. `ρ₁ * ‖A‖ < 2` avoids division by a possibly zero norm. The strict endpoint is necessary: on ℝ, A=I and ρ₁=2 give ‖I−2I‖=1; ρ₁=0 likewise fails on a nonzero space. Thus the excluded endpoints are mathematically explained, not an omitted valid endpoint.

Witness dependence and traps: the conclusion contains no existential witness. The proof's β depends only on A through α and ‖A‖ and on ρ₁, never on v. A=I, α=1, ρ₁=1 on ℝ supplies a nonvacuous example. No project-defined bundle occurs. Norms and inner products mean their standard objects; no derivative, integral, arbitrary choice or junk value is used. The statement is readable. None of the compact-support, L∞ duality or L¹ weak-subsequence traps applies; the vector target correctly has inner-product geometry.

Mechanical warnings and verification: `python3 tools/mfg.py coherence` was run read-only by the coordinating auditor and exited 0 (686 notes, 0 problems). It printed no warning for this statement, and no zero-argument `Prop` warning. Its three unrelated open-task warnings concern GPSM notes; the global missing-upstream-note count is not a statement-specific warning. I inspected the named declaration, its independent challenge, relevant definitions, and the local source; I did not compile, record an audit, or inspect another comparison. No new axiom or formal proof certification is claimed by this review.
