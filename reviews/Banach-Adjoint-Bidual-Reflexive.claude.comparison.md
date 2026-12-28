# Banach-Adjoint-Bidual-Reflexive: Claude's comparison

Verdict: PASS. The note and its three Lean declarations state Brezis, Theorem 3.24 together with Remark 15:
- `D(A*)` is dense when `F` is reflexive;
- `G(A**) = (J_E × J_F)(G(A))`;
- the packaged form of `A** = A`.

The hypotheses are densely defined, closed, and reflexive. `A** = A` is necessarily expressed through the canonical embeddings, and that is done faithfully. Part 1 uses only reflexivity of `F` and drops completeness of `E`. That is true, and it matches Remark 15 and the proof of Theorem 3.24, step 1. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Brezis (2011), Theorem 3.24, printed p. 72.**
- Hypotheses: `E` and `F` are reflexive Banach spaces, and `A : D(A) ⊂ E → F` is densely defined and closed.
- Conclusion: `D(A*)` is dense in `F*`, so `A**` is well defined from `D(A**) ⊂ E**` to `F**`. Viewed as an unbounded operator from `E` into `F` (through `J_E` and `J_F`), `A** = A`.
- Proof, step 1: it uses only reflexivity of `F`, the strict separation of `[0, φ]` from the closed `G(A)` in `E × F`, and the definition of `D(A*)`.
- Proof, step 2: `G(A**) = G(A)^⊥⊥ = G(A)`, since `A` is closed.

**Brezis (2011), §2.6, Remark 15, printed p. 44.** If `A` is closed and `F` is reflexive, then `D(A*)` is norm-dense in `F*`.

**Standing assumption.** The setting is real, as in all of Brezis outside §11.4.

## Comparison

**The definition used.** The definition is `banachAdjoint`, which I checked in the comparison for Banach-Adjoint-Is-Closed. It is Brezis's `D(A*)`, with `A*v` the unique continuous extension, and the value 0 only when `D(A)` isn't dense.
- `banachAdjoint A` is on its genuine branch by `hA_dense`.
- `banachAdjoint (banachAdjoint A)` is on its genuine branch because of part 1.

So the double adjoint is never the junk value here.

**Reflexivity.** `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)` says that the canonical isometry `J_F` is onto, which is Brezis's definition of reflexivity. A normed space with surjective `J` is isometric to the complete space `F**`, so it is Banach automatically. Assuming normed spaces therefore loses nothing wherever reflexivity is assumed.

**Source against note.**
- Item 1 is Remark 15 and step 1 of the theorem, with only `F` reflexive and `E` an arbitrary normed space.
- Item 2 is the graph form of `A** = A`.
- Item 3 is the packaged form: `D(A*)` is dense, `u ∈ D(A) ⟺ J_E u ∈ D(A**)`, and `A**(J_E u) = J_F(Au)`. Together with surjectivity of `J_E`, item 3 says that `A**` is `A` transported by `J_E` and `J_F`, which is Brezis's "viewed as an unbounded operator from E into F, A** = A".

Nothing is lost.

**Note against Lean.**
- `banachAdjoint_domain_dense_of_reflexive (hA_dense) (hA_closed) (hF) : Dense (banachAdjoint A).domain` is item 1.
- `banachAdjoint_bidual_graph_eq (hA_dense) (hA_closed) (hE) (hF)` states that the graph of `banachAdjoint (banachAdjoint A)` equals `A.graph.map (J_E.prodMap J_F)`. This is item 2.
- `banachAdjoint_bidual_eq` has `[CompleteSpace E]` and `[CompleteSpace F]`, and the same hypotheses. It states the conjunction of: the domain is dense; for all `u : E`, `u ∈ A.domain ↔ J_E u ∈ (banachAdjoint (banachAdjoint A)).domain`; and for `u : A.domain` and `u''` in the domain of the double adjoint representing `J_E u`, the double adjoint of `u''` is `J_F (A u)`. This is item 3, with "Banach" made explicit.

The completeness instances in item 3 are redundant given reflexivity, but harmless, and match the note's wording.

**Proof sketch of the generalization (for the `ruled` rows).**
- Item 1 for arbitrary normed `E`:
  - Take `φ ∈ F**` vanishing on `D(A*)`, and write `φ = J_F y`.
  - If `y ≠ 0`, then `(0, y) ∉ G(A)`, which is closed. Hahn–Banach separation, valid in any real normed space, here `E × F`, gives `(f, v) ∈ E* × F*` with `f(u) + v(Au) = 0` on `D(A)` and `v(y) ≠ 0`.
  - Then `v ∈ D(A*)`, so `φ(v) = v(y) = 0`, a contradiction.
  - So `D(A*)^⊥ = 0`, and `D(A*)` is dense by Hahn–Banach.
- Item 2: Brezis's step 2 is algebra with annihilators, `G(A)^⊥⊥ = closure G(A)`, which is the bipolar theorem in a normed space. It uses reflexivity of `E` and `F` to identify `(E* × F*)*` with `E × F`. No further completeness is needed.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | ruled | plan.md section 14 (normed or Banach spaces as the argument requires). For item 1, `E` needn't be complete or reflexive, by the sketch above. Where `hE` is assumed, completeness is automatic. |
| `F`, `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | standing | Brezis's real Banach `F`. Completeness follows from `hF`, which every declaration assumes. |
| `[CompleteSpace E]`, `[CompleteSpace F]` (third declaration only) | source | "reflexive Banach spaces". |
| `A : E →ₗ.[ℝ] F` | source | An unbounded linear operator. |
| `hA_dense` | source | "densely defined". |
| `hA_closed : A.IsClosed` | source | "closed". |
| `hF` (`J_F` surjective) | source | "F reflexive". It is the only reflexivity used in item 1, as in Remark 15. |
| `hE` (`J_E` surjective; items 2 and 3) | source | "E reflexive". |
| `u`, `u''` in item 3 | typing | The pointwise form of `A** = A` across the distinct Lean types `E` and `E**`. |

**Vacuity and junk values.** Both adjoints are on their genuine branches, as explained above. The hypotheses are satisfiable, for example by any bounded operator between finite-dimensional or Hilbert spaces. There are no integrals, `fderiv` or division.

**Constants and witnesses.** None.

**Readability.** Reflexivity is stated as surjectivity of the canonical embedding, which is standard.

**Weak target.** No: all of Theorem 3.24 is stated.
