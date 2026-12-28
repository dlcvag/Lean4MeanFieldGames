# Fidelity comparison: Cone-Perturbation-Proper-Closed-Convex

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter III, Section 5: hypotheses (5.10)-(5.13), the primal problem (5.14)-(5.16), the perturbation function (5.17)-(5.20), Lemma 5.1 and Lemma 5.2 with proof, printed pp. 63-65 (PDF pp. 78-80; PDF = printed + 15; confirmed by the header "63" on PDF 78). Also Chapter I, Definition 2.1-2.2 and the definition of Gamma_0 (proper, convex, lower semicontinuous functions; pp. 7-8, 15-16), and Proposition I.3.1 used in the proof.

Premises:

- Standing: V, V* and Y, Y* are pairs of locally convex spaces in duality (p. 63, "As in the preceding sections").
- (5.10) A is a non-empty closed convex subset of V, J is a convex lower semicontinuous function of A into R; C is a closed convex cone of Y ordering Y by (5.1). (5.11) B convex with respect to the order. (5.12) for p* in C*, u -> <p*,Bu> lsc on A. (5.13) {u in A : Bu <= 0} non-empty.
- (5.17) Phi(u,p) = J(u) if u in A and Bu <= p, +infinity otherwise. It "cannot take the value -infinity and, from (5.12), is not identically +infinity: thus it is proper" (the book's wording refers to (5.13)).
- Lemma 5.2: Phi belongs to Gamma_0(V x Y), i.e. is proper, convex and lsc. Proof: Phi = J-hat + indicator of E (5.22), J-hat lsc convex, E closed convex by Lemma 5.1 (needs (5.12)), proper, then Proposition I.3.1.

## Note Statement and Lean compared with this

Note Statement: V, Y normed; A non-empty closed convex; K closed pointed convex cone; J convex and lsc on A; B K-convex and scalarwise lsc; Phi as in (5.17) valued in extended reals; then Phi is proper, lsc on V x Y, and its real part is convex on the effective domain. Lean (`Challenges/AnalysisBase/Convex/ConeConstraints.lean`, `conePerturbation_proper_lsc_convexOn`; solution in `lean/AnalysisBase/Convex/ConeConstraints.lean`):

`IsProper Φ ∧ LowerSemicontinuous Φ ∧ ConvexOn ℝ {w | Φ w < ⊤} (fun w => (Φ w).toReal)`, with `Φ w = if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then ↑(J w.1) else ⊤`.

Definitions opened (`lean/AnalysisBase/Spec/Convex/Basic.lean`): `IsProper f := (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`, which is the book's "proper" (never -infinity, not identically +infinity). `LowerSemicontinuous` is the Mathlib notion for the order topology of EReal, which is lsc of an extended-real function. Mathlib has no scalar multiplication on EReal, so convexity is stated as convexity of the real values on the effective domain; because Phi never takes ⊥, convexity of the extended function Phi (Definition 2.1) is exactly "the domain is convex and the real part is convex on it", and `ConvexOn` includes convexity of the domain. So Gamma_0 membership is faithfully encoded. `toReal` is only applied on {Phi < top}, where Phi = ↑(J w.1), a real number (never ⊥ since J is real valued); no junk.

Differences from the source: normed spaces for the duality pairs; non-emptiness of the feasible set (5.13) is replaced by A non-empty. My proof sketch that this suffices: if u_0 is in A then (u_0, B u_0) satisfies p - B u_0 = 0 in K (0 is in K), so Phi(u_0, B u_0) = J(u_0) is finite and Phi is proper; (5.13) was only used for this properness. Nothing else in Lemma 5.2 uses (5.13).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Y (Type) | typing | Carriers. |
| [NormedAddCommGroup V] [NormedSpace ℝ V] | ruled | plan.md section 14: normed spaces; specialisation of the locally convex duality setting; see Lemma 5.1 comparison for the sketch of why the specialisation is harmless. |
| [NormedAddCommGroup Y] [NormedSpace ℝ Y] | ruled | plan.md section 14 (The setting): same as the row above, for Y with its strong dual. |
| A : Set V | source | (5.10). |
| hA_ne : A.Nonempty | source | (5.10) A non-empty. It also provides the properness witness (replacing (5.13), sketch above). |
| hA_closed : IsClosed A | source | (5.10). |
| hA_conv : Convex ℝ A | source | (5.10). |
| K : PointedCone ℝ Y | source | The cone C (5.1), pointed in the book's sense. |
| hK_closed : IsClosed ↑K | source | C closed convex cone (5.10 context). |
| J : V → ℝ | source | J : A -> R (5.10); total on V, only A matters (typing). |
| hJ_conv : ConvexOn ℝ A J | source | (5.10). |
| hJ_lsc : LowerSemicontinuousOn J A | source | (5.10). |
| B : V → Y | source | (5.11)-(5.12). |
| hB_conv | source | (5.11). |
| hB_lsc | source | (5.12). |

The `let Φ` in the conclusion is the definition (5.17), not a hypothesis. It uses `open Classical` for the decidability of the membership test, a typing matter.

## Constants and witnesses

No constants; the conclusion is a conjunction of three properties of the function Phi built from the data. The witness of properness is (u_0, B u_0) for any u_0 in A, as in the source (where (5.13) provides a feasible u_0).

## Traps

- Junk values: `toReal` of EReal is 0 at ⊥ and ⊤, but is applied only on {Phi < top}, where it is exactly J w.1. EReal `⊤` is the +infinity of (5.17). No fderiv, integral or division.
- Vacuity: satisfiable (V = Y = R, A = V, K = [0, infinity), J and B convex continuous). The conclusion is not trivial: it fails if A, K, or the lsc of B is dropped (cf. the example in the comparison of Cone-Constraint-Sets-Closed-Convex).
- Whether the Statement stands alone: yes; Phi is defined in the Statement; "dual cone K*" appears undefined in this Statement (it is the standard K* = {q in Y* : q >= 0 on K} and is defined in the sibling note); minor readability finding. Only LaTeX.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Lean is Lemma III.5.2 (Phi in Gamma_0) in the normed-space setting with a harmless weakening of (5.13); the extended-real encoding of Gamma_0 is faithful.
