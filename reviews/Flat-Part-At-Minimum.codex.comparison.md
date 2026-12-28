# Fidelity audit: Flat-Part-At-Minimum

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1238–1243` (Tran2021, author source).

Definition 4.22: for continuous periodic uniformly coercive H convex in p, the minimum level set of Hbar has nonempty interior in Rⁿ. The minimum is global and attained; a flat piece of a nonminimal level does not qualify. Any auxiliary definition for an arbitrary real function must say that it extends this geometric notion and must encode an actual global minimum.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| f : ℝⁿ → ℝ, beyond effective Hamiltonians | ruled (plan.md section 14) |
| p : ℝⁿ, candidate minimizer | source |
| q : ℝⁿ, every comparison point in IsMinOn | source |
| f(p) ≤ f(q) for every q | source |
| nonempty interior of the minimizer set | source |

## Comparison and definition checks

`lean/PDEBase/Spec/HamiltonJacobi/FlatParts.lean:28` defines exactly the set in the note. The source restricts its discussion to convex effective Hamiltonians with an attained minimum. The note explicitly extends the geometric predicate to arbitrary real functions, which serves the flat-part equivalence and splitting results.

Proof sketch for the generalization allowed by plan.md section 14: if p₀ is a global minimizer, then p is a global minimizer iff f(p)=f(p₀). One direction uses both minimum inequalities and antisymmetry; the other substitutes that equality in the minimum inequality at p₀. Therefore the sets, and hence their interiors, agree. No convexity or continuity is needed. If no minimum is attained, there are no minimizers and the predicate is false.

Body: PASS. Carrier/type: PASS, explicit Euclidean space and real values; no unnecessary algebraic generality. Representative independence: PASS, ordinary pointwise functions and ordinary topology. Characterization: PASS, it requires global minima with nonempty interior, not a constant patch at some other level. Arbitrary choice/junk values: PASS, no sInf, minimizer selection or fallback minimum appears. Constant functions satisfy it; ‖p‖² fails in positive dimension; dimension zero has one point and the predicate correctly holds. There are no theorem witnesses or constants whose dependencies could be weakened. None of the support, L∞ duality, vector-target or L¹ compactness traps occurs.

Verdict: PASS

Mechanical check: `mfg.py coherence` reported 1421 notes, 0 problems, and an informational count of 349 upstream declarations without notes. No zero-argument Prop warning was printed for these declarations. Direct inspection found no hidden theorem-valued field. `mfg.py audit-form` is the final form check; this is a statement audit, not a new compilation or kernel replay.
