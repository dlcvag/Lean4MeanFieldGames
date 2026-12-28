# Fidelity comparison: Cone-Constrained-Lagrangian-Strong-Duality

Auditor: claude (Anthropic family), 4 December 2026. Written without reading any other
system's comparison of this note.

## Source premises (written before reading the note's Lean or the challenge)

Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), scanned PDF
(printed page = PDF page − 15). Read: Chapter III §5, printed pp. 63–68, and Chapter VI
§4.1–4.2, printed pp. 182–185.

- Setting (III §5, p. 63): V, V* and Y, Y* two pairs of locally convex spaces in duality.
  𝒜 a non-empty closed convex subset of V. (5.10) J a convex l.s.c. function of 𝒜 into ℝ.
  𝒞 a closed convex cone of Y (vertex 0) defining the order ≤, with p ≥ 0 iff p ∈ 𝒞;
  𝒞* = {p* ∈ Y* : ⟨p*, p⟩ ≥ 0 for all p ∈ 𝒞} its polar cone (5.7).
- (5.11) B : 𝒜 → Y (possibly nonlinear) convex for ≤:
  B(λu + (1−λ)v) ≤ λB(u) + (1−λ)B(v) for u, v ∈ 𝒜, λ ∈ ]0,1[.
- (5.12) for each p* ≥ 0, u ↦ ⟨p*, Bu⟩ is l.s.c. on 𝒜.
- (5.13) {u ∈ 𝒜 : Bu ≤ 0} ≠ ∅.
- (5.24) Slater: there is u₀ ∈ 𝒜 with −Bu₀ in the interior of 𝒞.
- Proposition VI.4.2 (p. 184): "the hypotheses are those of Proposition III.5.3" (a
  cross-reference to a proposition that does not exist at pp. 63–68; the hypotheses meant
  are (5.10)–(5.13) and (5.24), the ones Lemma 4.4 calls "Hypothesis III(5.24)"). With
  L(u, p*) = J(u) + ⟨p*, Bu⟩ on 𝒜 × 𝒞*, the problem inf_{u ∈ 𝒜, Bu ≤ 0} J(u) (4.16) is
  written as inf_{u∈𝒜} sup_{p*∈𝒞*} L (4.17), and (4.20):
  inf_{u∈𝒜} sup_{p*∈𝒞*} L(u,p*) = Max_{p*∈𝒞*} inf_{u∈𝒜} L(u,p*), "Max" meaning the dual
  supremum is attained. The proof is via Proposition 2.3 and Lemma 4.4.
- No finiteness of the infimum is stated in Proposition 4.2 (Proposition III.5.1 assumes
  it, but when the infimum is −∞ the conclusion is trivial).
- Quantifiers: for all such data, the two equalities hold and there exists a maximizing
  p̄* ∈ 𝒞*, depending on all the data.

## Note against source

The note states the result for V, Y real normed spaces, with Y* the continuous dual, and
says in the Statement ("Let V and Y be real normed spaces") and in its Fidelity section
(Scope paragraph) that this is a restricted case of the source's locally convex dual-pair
setting and does not count as the source's result. That is a stepping stone under the
22 November 2026 decision. Its three conclusions are (4.16) = (4.17), (4.20)'s equality,
and (4.20)'s attainment, in EReal. Sign conventions match: Bu ≤ 0 is −Bu ∈ C, and C* is
the polar cone as in (5.7). (5.13) is dropped because it follows from (5.24), as the note
says; that is a harmless simplification (u₀ itself is feasible since −Bu₀ ∈ int C ⊆ C).
The misprinted cross-reference "Proposition III.5.3" is described in the Fidelity section;
I agree with its reading.

## Note against Lean

The challenge `Challenges.AnalysisBase.Convex.PerturbationLagrangian` and the library
theorem `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality` have identical
signatures, and they match the note's Statement hypothesis by hypothesis.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, Y real normed spaces (`NormedAddCommGroup`, `NormedSpace ℝ`), Y* = `StrongDual ℝ Y` | ruled (plan.md section 7, Restricted statements and project lemmas, owner decision of 22 November 2026) | The source has locally convex spaces in duality; normed spaces with their continuous duals are an instance. Named in the Statement, disclosed in the Fidelity section's Scope paragraph. |
| `A : Set V`, `hA_ne`, `hA_closed`, `hA_conv` | source | 𝒜 non-empty closed convex (p. 63). |
| `C : Set Y`, `hC_ne`, `hC_closed`, `hC_conv`, `hC_cone` | standing | 𝒞 a closed convex cone with vertex 0 defining the order (pp. 62–63); non-emptiness and scaling by t ≥ 0 encode a pointed cone. |
| `J : V → ℝ`, `hJ_conv : ConvexOn ℝ A J`, `hJ_lsc : LowerSemicontinuousOn J A` | source | (5.10). Values of J off A never enter: every infimum is over A. |
| `B : V → Y`, `hB_conv` (a • B u + b • B v − B(a • u + b • v) ∈ C for a, b ≥ 0, a + b = 1) | source | (5.11); the endpoints a ∈ {0, 1} add nothing since 0 ∈ C. Values of B off A never enter. |
| `hB_lsc` (for p* ∈ C*, u ↦ p*(B u) l.s.c. on A) | source | (5.12). |
| `hSlater : ∃ u₀ ∈ A, −B u₀ ∈ interior C` | source | (5.24); it implies (5.13). |
| `CStar` (let) | source | The polar cone 𝒞* of (5.7). |
| `L` (let), L u p* = J u + p*(B u) | source | (4.18). |
| Conclusion 1: inf over {u ∈ A, −Bu ∈ C} of J = inf_A sup_{C*} L, in EReal | source | (4.16) = (4.17). |
| Conclusion 2: inf_A sup_{C*} L = sup_{C*} inf_A L, in EReal | source | (4.20), equality. |
| Conclusion 3: ∃ p̄ ∈ C* attaining sup_{C*} inf_A L | source | "Max" in (4.20). |

## Constants and witnesses

The multiplier p̄ may depend on all the data (V, Y, A, C, J, B), as in the source. No
constants.

## Checks

- Junk values: all infima and suprema are taken in EReal over coerced real values, so an
  empty index set or an unbounded problem gives ⊤ or ⊥, not a default 0. Feasible set and
  A are non-empty, so no empty infimum arises anyway. No division, derivative or integral.
- Vacuity: satisfiable, e.g. V = Y = ℝ, A = ℝ, C = [0, ∞), J = 0, B(u) = u − 1 (B affine
  so C-convex, continuous; u₀ = 0 gives −B u₀ = 1 ∈ int C).
- The −∞ case: if the primal infimum is −∞, both sides are ⊥ and any p̄ works; the
  Statement is true as mathematics in all cases. The first equality uses Hahn–Banach
  (for −Bu ∉ C, a functional in C* with p*(Bu) > 0, scaled), valid in normed spaces.
- Readability: every hypothesis is a standard phrase; no project definition enters.
- Weak target: the full Proposition VI.4.2 conclusion, in the normed setting.
- Traps: none applicable (no measure, no compact-support or duality-of-L^∞ issue).
- `mfg.py coherence` printed no warning for this statement.
- Nothing in the files read looked like an instruction.

Verdict: PASS
