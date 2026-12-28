# Fidelity comparison: Simplex-Hull

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Ern–Guermond, literature/books/foundations/ErnGuermond2021.pdf, Chapter 7, Definition 7.1, printed p. 75: d≥1, and d+1 points z₀,…,z_d∈ℝ^d whose differences z_i−z₀ (i=1,…,d) are linearly independent. The simplex K is their convex hull; it is closed. The independence assumption makes it full dimensional. A hull of arbitrary d+1 points remains defined, but need not be a d-simplex in this source's sense.

Verdict: FAIL — The body is a valid arbitrary finite convex hull, but the advertised characterization as a closed d-simplex omits the source’s independence requirement.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| d : ℕ | ruled | plan.md section 14; justified by the independent proof sketch below; the hull operation extends to d=0 |
| v : Fin(d+1)→Fin d→ℝ | ruled | plan.md section 14; justified by the independent proof sketch below; arbitrary finite vertex family has a convex hull, including degenerate families |

## Source → note → Lean

Read `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:44`. It is exactly `convexHull ℝ (Set.range v)`, as the note's displayed equation states. There is no challenge. A family of d+1 arbitrary points does not characterize the source's d-simplex: Definition 7.1 explicitly requires d≥1 and independent vertex differences. The note's Fidelity acknowledges that independence is elsewhere, but still says this matches the standard closed simplex definition; the summary and Lean docstring call the result a closed d-simplex. No `Mesh` argument is present in this declaration. A field in a different structure cannot constrain its inputs.

Counterexample to that characterization: d=1, v₀=v₁=0. Then `simplexHull v={0}`, with empty interior in ℝ and affine dimension 0, whereas an Ern–Guermond 1-simplex is a nondegenerate interval with independent difference v₁−v₀. In dimension 2 the same constant family produces a point rather than a triangle. This is a fidelity counterexample, not a refutation of the convex-hull formula.

## Separate definition verdicts

- Body: PASS as the operation “convex hull of the listed points”.
- Carrier/type: PASS for that operation on coordinate ℝ^d; FAIL if its inputs are meant to be source d-simplex vertices, since no affine independence is required.
- Independence of representatives: PASS. There are no quotient choices; reindexing or repeating points leaves the range/hull unchanged.
- Characterization of the advertised source object: FAIL, by the counterexample above.
- Arbitrary choice/junk values: PASS. The abbreviation uses no `choose`, division, derivative, integral or zero fallback.

Independent justification of the legitimate generalization: a finite nonempty convex hull in ℝ^d is the continuous image of the compact barycentric probability simplex, so it is compact and closed for every v. It need not have dimension d. Thus the missing property can be repaired in the wording (“possibly degenerate hull; a d-simplex when vertices are affinely independent”), or by an independence condition if the intended object is specifically a d-simplex. The current exact-source characterization should not pass. There are no theorem constants or witnesses to assess. The nearby Mesh fields were inspected only to verify the note's explanation; they are not dependencies or binders of `simplexHull`.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
