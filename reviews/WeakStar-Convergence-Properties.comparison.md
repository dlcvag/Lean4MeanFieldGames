# Fidelity comparison: WeakStar-Convergence-Properties

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.4, Proposition 3.13, printed p. 63 (PDF p. 78); its proof says "copy the proof of Proposition 3.5" (printed p. 58, not opened separately; the relevant argument is Banach-Steinhaus, Corollary 2.3 on p. 33, which I read). Standing setting: E is a Banach space (Chapter 3), (f_n) a sequence in E', f in E'. The proposition has four clauses: (i) f_n converges to f in sigma(E', E) if and only if <f_n, x> -> <f, x> for every x in E. (ii) If f_n -> f strongly then f_n -> f in sigma(E', E''); and if f_n -> f in sigma(E', E'') then f_n -> f in sigma(E', E). (iii) If f_n -> f in sigma(E', E), then (||f_n||) is bounded and ||f|| <= liminf ||f_n||. (iv) If f_n -> f in sigma(E', E) and x_n -> x strongly in E, then <f_n, x_n> -> <f, x>. The boundedness in (iii) uses the uniform boundedness principle and so completeness of E.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` | source | Real Banach space; completeness is used for clause (iii). |
| `f : ℕ → StrongDual ℝ E` | source | Sequence (f_n) in E'. |
| `f₀ : StrongDual ℝ E` | source | The candidate limit f in E'. |
| clause 1: `Tendsto (toWeakDual (f n)) → toWeakDual f₀ ↔ ∀ x, Tendsto (f n x) (f₀ x)` | source | Clause (i). |
| clause 2: norm convergence implies convergence in `WeakSpace ℝ (StrongDual ℝ E)` | source | First half of (ii), sigma(E', E''). |
| clause 3: convergence in `WeakSpace ℝ (StrongDual ℝ E)` implies weak-star convergence | source | Second half of (ii). |
| clause 4: pointwise convergence implies `IsBounded (range f) ∧ ‖f₀‖ ≤ liminf ‖f n‖` | source | Clause (iii). Hypothesis is pointwise convergence, which is equivalent to weak-star convergence by (i). |
| clause 5: `∀ u x, (∀ y, f n y → f₀ y) → u → x → f n (u n) → f₀ x` | source | Clause (iv). |

Constants and witnesses: none are existentially quantified.

## Traps

- Junk value check, `liminf`: `Filter.liminf` of a real sequence is a `sSup`-based value, and is junk (0) if the sequence is not bounded above or below. The statement conjoins `IsBounded (range f)` with the liminf inequality, and the proof of boundedness precedes the use; the sequence (||f_n||) is bounded and nonnegative, so the liminf is the genuine one. The printed Statement says "bounded and ||f_0|| <= liminf", which is true as mathematics without any convention.
- Topology check: three different topologies on E' occur (norm, sigma(E', E''), sigma(E', E)). The Lean uses `StrongDual` with norm, `WeakSpace ℝ (StrongDual ℝ E)` for sigma(E', E''), and `WeakDual ℝ E` for sigma(E', E). Correctly matched to the book's three.
- Vacuity: E = R, f_n = constant sequences; each clause is satisfiable and non-trivial.
- Restriction of class: none. Sequences only, as in the book. All four clauses (five in Lean, because (ii) has two implications) are present.
- Stand-alone Statement: all five bullets are written out in the Statement with E', E'' and the three topologies named. The Statement says "Banach space E". Fine.
- Fidelity section: says "all four clauses (i)-(iv) ... as a five-part conjunction". Accurate.
- Mathlib restatement: no. The proof uses `banach_steinhaus` and several topological lemmas; clause (i) is a restatement of Mathlib's `WeakDual.tendsto_iff_forall_eval_tendsto`, but the whole is not one or two lemmas.

Verdict: PASS

Reasons: all clauses of Proposition 3.13 appear, with the right topologies, for real Banach spaces as in the book. The liminf is not a junk value because boundedness is part of the same conclusion.
