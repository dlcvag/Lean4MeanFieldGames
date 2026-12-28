# Banach-Adjoint-Graph-Orthogonal: Claude's comparison

Verdict: PASS. Both parts of the note (the pointwise graph criterion and `I[G(A*)] = G(A)^⊥`) are Brezis's relation on printed p. 45, which he states with its proof line: `[v, f] ∈ G(A*) ⟺ −⟨f, u⟩ + ⟨v, Au⟩ = 0 for all u ∈ D(A)`. The two Lean declarations state exactly these. The isomorphism `I` is realized faithfully, by `LinearEquiv.skewSwap` followed by `ContinuousLinearMap.coprodEquiv`, and the annihilator by `orthogonalBilin` for the dual pairing. Dropping completeness of `E` and `F` is allowed and harmless. There is no challenge, so the note is compared with the Lean alone.

## Premises from the source, written before reading the Lean

**Brezis (2011), §2.6, printed p. 45.**
- Standing setting: real Banach spaces `E` and `F`, and a densely defined unbounded linear operator `A : D(A) ⊂ E → F`.
- `I : F* × E* → E* × F*` is defined by `I([v, f]) = [−f, v]`, and `E* × F*` is read as `(E × F)*`.
- The relation is `I[G(A*)] = G(A)^⊥`, where `G(A)^⊥` is the annihilator in `(E × F)*` of the graph `G(A) ⊂ E × F`.
- The proof line gives the pointwise form: `[v, f] ∈ G(A*) ⟺ ⟨f, u⟩ = ⟨v, Au⟩ for all u ∈ D(A) ⟺ −⟨f, u⟩ + ⟨v, Au⟩ = 0 for all u ∈ D(A)`.
- Quantification: for every `v ∈ F*` and `f ∈ E*`.

## Comparison

**The definition used.** The definition is `banachAdjoint`. I checked it in the comparison for Banach-Adjoint-Is-Closed: its domain is Brezis's `D(A*)`, and its value is the unique continuous extension when `D(A)` is dense. The junk branch is excluded by `hA`.

**Source against note.** Part 1 is the pointwise equivalence and part 2 is `I(G(A*)) = G(A)^⊥`. In the note, `I : F* × E* → (E × F)*` is `(v, f) ↦ ((u, y) ↦ −f(u) + v(y))`, which is Brezis's `I` composed with the canonical identification of `E* × F*` with `(E × F)*`. Completeness is dropped, and the note says so.

**Note against Lean.**
- `mem_banachAdjoint_graph_iff hA v f : (v, f) ∈ (banachAdjoint A).graph ↔ ∀ u : A.domain, −f u + v (A u) = 0` is part 1 exactly.
- `banachAdjoint_graph_skewSwap_eq_orthogonalBilin hA` states that the image of `(banachAdjoint A).graph` under `skewSwap` and then `coprodEquiv` equals `A.graph.orthogonalBilin (topDualPairing ℝ (E × F)).flip`.
  - `skewSwap (v, f) = (−f, v)`.
  - `coprodEquiv (g, h) = g.coprod h`, that is, `(u, y) ↦ g u + h y`.
  - So the map sends `(v, f)` to `(u, y) ↦ −f u + v y`, which is the note's `I`.
  - `orthogonalBilin` with the flipped dual pairing is `{ψ ∈ (E × F)* | ψ(z) = 0 for all z ∈ G(A)}`, which is the annihilator.

  This is part 2 exactly. (The proof's `simp` unfolds these same lemmas: `skewSwap_apply`, `coprodEquiv_apply`, `mem_orthogonalBilin` and `topDualPairing_apply`.)

**Proof sketch of the generalization (for the `ruled` rows).**
- Forward direction: if `(v, f)` lies in the graph, then `f = A*v` extends `v ∘ A`, so `f(u) = v(Au)` on `D(A)`.
- Backward direction: if `f(u) = v(Au)` on `D(A)`, then `|v(Au)| ≤ ‖f‖‖u‖`, so `v ∈ D(A*)`. Both `f` and `A*v` are continuous extensions of the same functional on the dense set `D(A)`, so they agree.
- Part 2 is a restatement of part 1 through the linear equivalence: every `ψ ∈ (E × F)*` is `(u, y) ↦ g(u) + h(y)` with `g = ψ ∘ inl` and `h = ψ ∘ inr`.
- Completeness of `E` and `F` is used nowhere: the extension takes values in `ℝ`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | ruled | plan.md section 14 (functional analysis in normed or Banach spaces as the argument requires). Completeness of Brezis's Banach `E` is dropped, and the sketch above shows it is unused. |
| `F`, `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | ruled | plan.md section 14, as for `E`. |
| `A : E →ₗ.[ℝ] F` | source | An unbounded linear operator. |
| `hA : Dense A.domain` | source | "densely defined". |
| `v : StrongDual ℝ F`, `f : StrongDual ℝ E` (first declaration) | source | `[v, f] ∈ F* × E*`. |

**Vacuity and junk values.** `hA` selects the genuine branch of `banachAdjoint`. The hypotheses are satisfiable by any bounded operator. There is no `fderiv`, integral or division.

**Constants and witnesses.** None.

**Readability.** The note states `I` and the annihilator in ordinary language.

**Weak target.** No.
