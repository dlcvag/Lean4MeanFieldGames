# Fidelity comparison: Eberlein-Smulian-Reflexive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Theorem 3.19 (Eberlein–Šmulian), printed p. 70 (PDF p. 85; printed 70 visible on the page, so printed = PDF − 15). Setting: Chapter 3, real Banach space E. Hypothesis: every bounded sequence in E admits a subsequence converging weakly, i.e. in the topology σ(E, E') (for each f in E', f(u_{φ(n)}) converges to f(x) for some x in E). Conclusion: E is reflexive (the canonical injection J : E → E'' is onto). The text says the proof is delicate and omits it (references Problem 10); the theorem is the converse of Theorem 3.18. The limit x is in E (weak convergence in E, not in E'').

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.EberleinSmulian`; compared with the note's signature: identical).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | standing | Real normed space; Brezis works over R. |
| `[CompleteSpace E]` | source | Banach space (Theorem 3.19 is stated for a Banach space). |
| `hseq : ∀ u : ℕ → E, IsBounded (range u) → ∃ x φ, StrictMono φ ∧ ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x))` | source | "Every bounded sequence admits a weakly convergent subsequence". `IsBounded (range u)` is sup‖u_n‖ < ∞; `StrictMono φ` is a subsequence; the Tendsto clause for all f in E' is σ(E, E')-convergence to x ∈ E. |
| conclusion `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` | source | J : E → E'' surjective, i.e. reflexive (Brezis Section 3.5). |

## Constants and witnesses

In the hypothesis, x and φ are witnesses that depend on the sequence u, as in the source (the weak limit and the subsequence depend on the sequence). The conclusion has none.

## Traps

- Weak versus weak-star versus norm: f ranges over `StrongDual ℝ E`, the whole norm dual E', and the limit x ∈ E; this is exactly weak convergence σ(E, E'). Weak-star convergence (testing against E in E') or norm convergence is not used. Does not arise as a defect.
- Junk values: none (no division, integral, finrank, supremum). Boundedness is `Bornology.IsBounded (Set.range u)`, a property, not an `sSup` expression.
- Vacuity: the hypothesis hseq is satisfiable (for example E = R by Bolzano–Weierstrass, or any reflexive space by Brezis Theorem 3.18 plus Kakutani); the conclusion is nontrivial (fails for ℓ¹ or c₀, whose bounded sequences without weakly convergent subsequences exist).
- Restriction of the source's class: none. E is an arbitrary real Banach space, and "bounded sequence" ranges over all sequences. The Lean hypothesis requires the subsequence property for every bounded sequence, exactly the book's.
- Reflexivity: `Surjective inclusionInDoubleDual ℝ E` is the book's J surjective, with the double dual `StrongDual ℝ (StrongDual ℝ E)`.
- Standalone Statement: it spells out the weak convergence condition, the strictly increasing index map, and the meaning of reflexive ("the canonical evaluation map from E into its strong bidual is surjective"); no undefined symbol. (The note's Fidelity mention of Whitley's argument is context, not statement.)
- `restates_mathlib`: no. Mathlib has no Eberlein–Šmulian theorem (grep for Eberlein and Šmulian returns nothing); the proof is about 400 lines of project work.

Verdict: PASS

The Lean statement is Brezis Theorem 3.19 verbatim in content (real Banach space, every bounded sequence has a σ(E, E') convergent subsequence implies J onto); every row is classified source, standing, typing or ruled.
