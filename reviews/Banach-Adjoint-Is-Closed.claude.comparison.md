# Banach-Adjoint-Is-Closed: Claude's comparison

Verdict: PASS. The note states Brezis, Proposition 2.17: the adjoint of a densely defined operator is closed. The Lean `banachAdjoint_isClosed` states exactly this for `banachAdjoint`, and that definition matches Brezis's definition of `A*`. The only change is that completeness of `E` and `F` is dropped, which section 14 of plan.md allows, and the statement remains true (sketch below). There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Brezis (2011), §2.6, printed pp. 43–45** (`literature/books/foundations/Brezis2011.pdf`).
- Standing setting: "Let E and F be two Banach spaces", over the reals. An unbounded operator is a linear map `A : D(A) ⊂ E → F` on a linear subspace `D(A)`.
- Definition of the adjoint, for densely defined `A`:
  - `D(A*) = {v ∈ F* ; ∃ c ≥ 0, |⟨v, Au⟩| ≤ c‖u‖ for all u ∈ D(A)}`.
  - `A*v` is the unique extension to `E` of `u ↦ ⟨v, Au⟩`, which is unique by density. Remark 14 notes that extension by continuity suffices, because `ℝ` is complete.
- **Proposition 2.17.** Let `A` be densely defined. Then `A*` is closed, that is, `G(A*)` is closed in `F* × E*`.
- Quantification: for every densely defined `A`. The proof uses only the relation `⟨v_n, Au⟩ = ⟨A*v_n, u⟩` and passage to the limit, never completeness of `E` or `F`.

## Comparison

**The definition used, `banachAdjoint` in `Spec/FunctionalAnalysis/UnboundedAdjoint.lean`.**
- **Domain.** It is `{v | u ↦ v(Au) is continuous on D(A)}`. A linear functional on the normed subspace `D(A)` is continuous exactly when it is bounded by `c‖u‖`, so this is Brezis's `D(A*)` exactly. It is a subspace, by the private lemmas.
- **Value.** When `D(A)` is dense, it is `ContinuousLinearMap.extend` of `v ∘ A` along the inclusion: the unique continuous extension, as in Remark 14. When `D(A)` isn't dense it is the junk value 0. That branch is excluded here by the hypothesis `hA`.
- **Well defined, and not an arbitrary choice.** The extension is unique, there are no representatives, and `Classical` appears only in the `if` on density.
- **Characterizes the source's notion.** Yes, on the dense branch.

**Source against note.** The note says that for real normed `E` and `F` and densely defined `A`, `A*` is closed. Brezis assumes Banach spaces. The note and the Lean docstring both say that completeness is dropped.

**Note against Lean.** The Lean is `(hA : Dense (A.domain : Set E)) : (banachAdjoint A).IsClosed`. `LinearPMap.IsClosed` means that the graph is closed in `StrongDual ℝ F × StrongDual ℝ E` with the product of the norm topologies, which is Brezis's `F* × E*`. This matches.

**Proof sketch of the generalization (for the `ruled` rows).** For `u ∈ D(A)`, the map `(v, f) ↦ −f(u) + v(Au)` is continuous on `F* × E*`, since evaluation at a point is continuous on a dual. By the characterization of the graph (Banach-Adjoint-Graph-Orthogonal, which uses only density and uniqueness of extension), `G(A*)` is the intersection over `u ∈ D(A)` of the zero sets of these maps, so it is closed. Completeness of `E` and `F` is never used, and `E*` and `F*` are complete in any case.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | ruled | plan.md section 14 (functional analysis in normed, Banach or Hilbert spaces as the argument requires). Brezis's real Banach `E`, with completeness dropped, which the sketch above justifies. |
| `F`, `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | ruled | plan.md section 14, as for `E`. |
| `A : E →ₗ.[ℝ] F` | source | An unbounded linear operator `A : D(A) ⊂ E → F`. |
| `hA : Dense A.domain` | source | "densely defined". |

**Vacuity and junk values.** `hA` puts `banachAdjoint` on its genuine branch. The hypotheses are satisfiable, by any bounded operator or any densely defined operator. There are no integrals, `fderiv` or division.

**Constants and witnesses.** None.

**Readability.** Every hypothesis can be stated in standard mathematical language.

**Weak target.** No: it is the full Proposition 2.17, in a more general setting.
