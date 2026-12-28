# Contraction-Semigroup-Differential-Properties: Claude fidelity audit

Verdict: PASS. The Lean states Evans §7.4.1 Theorem 1, assertions (i)–(iv), for a contraction semigroup and its generator. Assertions (iii) and (iv) are combined into a genuine `HasDerivAt`. The only change to the setting is that completeness of X is dropped, which section 14 of `plan.md` allows ("a Banach space where completeness is used"). Evans's proof does not use completeness. No hypothesis is excess and no junk value enters.

Auditor: Claude (Anthropic seat). Declaration: `AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties` (`lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean:81`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §7.4.1, printed pp. 434–436 (text extraction).

- Standing: X is a real Banach space. {S(t)}_{t≥0} is a family of bounded linear operators on X with (4) S(0)u = u, (5) S(t+s)u = S(t)S(s)u = S(s)S(t)u for t, s ≥ 0, and (6) t ↦ S(t)u continuous from [0, ∞) into X. It is a contraction semigroup if moreover (7) ‖S(t)‖ ≤ 1 for t ≥ 0. Section b then says "Henceforth assume {S(t)} is a contraction semigroup."
- (8) and (9): D(A) = {u : lim_{t→0⁺} (S(t)u − u)/t exists in X}, and Au is that limit.
- Theorem 1: assume u ∈ D(A). Then (i) S(t)u ∈ D(A) for each t ≥ 0; (ii) AS(t)u = S(t)Au for each t ≥ 0; (iii) t ↦ S(t)u is differentiable for each t > 0; (iv) d/dt S(t)u = AS(t)u for t > 0. The proof shows both one-sided quotients converge to S(t)Au, using ‖S(t − h)‖ ≤ 1 and continuity of s ↦ S(s)Au. It uses no completeness.

## Source against note

The note states (i)+(ii) for t ≥ 0 and (iii)+(iv) for t > 0, for X a real normed space. Dropping completeness is a generalization. My sketch that the general statement holds: step 1 passes the limit of h⁻¹(S(h)u − u) through the bounded operator S(t) and uses commutativity from (5). Step 2 writes the left quotient as S(t − h)(h⁻¹(S(h)u − u) − Au) + (S(t − h) − S(t))Au + S(t)Au, bounds the first term by ‖h⁻¹(S(h)u − u) − Au‖, and sends the second to 0 by strong continuity. Every step uses only the norm and the limits that the hypotheses supply, never the existence of a limit of a Cauchy sequence. So the theorem holds in any real normed space. Nothing is lost.

## Note against Lean

The Lean conclusion is `(∀ t ≥ 0, ∃ ht : S t u ∈ D(A), A ⟨S t u, ht⟩ = S t (A u)) ∧ (∀ t > 0, ∃ ht, HasDerivAt (fun s => S s u) (A ⟨S t u, ht⟩) t)`. This matches the note's items 1 and 2. `HasDerivAt` at t > 0 is two-sided, as in Evans. It concerns only a neighbourhood of t inside (0, ∞), so the unconstrained values S(s) for s < 0 play no role.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | ruled | Evans's real Banach space with completeness dropped. Section 14 of `plan.md` asks for completeness only where it is used, and my proof sketch above shows the generalization is true |
| `S : ℝ → X →L[ℝ] X` | typing | Evans's family {S(t)}_{t≥0} of bounded linear operators. Values for t < 0 are unconstrained and unused |
| `hS.map_zero : S 0 = id` | source | (4) |
| `hS.map_add : 0 ≤ t → 0 ≤ s → S (t+s) = S t ∘ S s` | source | (5). Commutativity follows by swapping t and s |
| `hS.strong_continuous : ∀ u, ContinuousOn (fun t => S t u) (Ici 0)` | source | (6) |
| `hS.norm_le_one : 0 ≤ t → ‖S t‖ ≤ 1` | source | (7) |
| `u : (semigroupGenerator S).domain` | source | "Assume u ∈ D(A)" |

The definition `semigroupGenerator S` (`lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`):
- **Body.** Its domain is {u | ∃ v, t⁻¹(S t u − u) → v as t → 0⁺}, and its value is that v. This is (8) and (9).
- **Carrier.** It is a `LinearPMap`. Its domain is a submodule, which the definition proves.
- **Well defined.** The value is `Classical.choose` of the existence of the limit. Limits along the non-trivial filter 𝓝[>] 0 in the Hausdorff space X are unique, so the choice does not matter. `mem_semigroupGenerator_graph_iff` proves the graph is exactly {(u, v) | quotient → v}.
- **Meaning.** It characterizes Evans's A, not merely agreeing with it.
- **Arbitrary choice.** None that is observable.

`IsContractionSemigroup` is (4)–(7) exactly.

## Constants and witnesses

None. The membership witness `ht` is a proof, so it is irrelevant to the value.

## Vacuity and junk values

There is no `deriv`. `HasDerivAt` asserts differentiability itself. The hypotheses are satisfiable (S(t) = id, A = 0). Part 2 restates the domain membership already given by part 1, which is harmless.
