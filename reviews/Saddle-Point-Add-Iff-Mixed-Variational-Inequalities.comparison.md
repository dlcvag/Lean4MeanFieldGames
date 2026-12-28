# Fidelity comparison: Saddle-Point-Add-Iff-Mixed-Variational-Inequalities

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §1, Proposition 1.7 and its proof, printed pp. 170-171, equations (1.21)-(1.24) (PDF pp. 185-186). I opened the page images of printed pp. 168-171, and printed p. 23 for Gâteaux differentiability.

Premises: (1.13)-(1.16) are in force for L = m + ℓ in the sense of the standing hypotheses; (1.21): for every u ∈ 𝒜, p ↦ ℓ(u,p) is concave and Gâteaux-differentiable, for every p ∈ ℬ, u ↦ ℓ(u,p) is convex and Gâteaux-differentiable; (1.22): p ↦ m(u,p) concave, u ↦ m(u,p) convex (no differentiability of m). Conclusion: (ū,p̄) ∈ 𝒜×ℬ is a saddle point of L iff (1.23) ⟨∂ℓ/∂u(ū,p̄),u-ū⟩ + m(u,p̄) - m(ū,p̄) ≥ 0 for all u ∈ 𝒜, and (1.24) the analogous inequality in p. The printed (1.23) and (1.24) contain misprints on p. 170 (in the page image the m-difference in (1.23) is printed with the same argument twice or with ū missing, and in (1.24) the m-term does not involve p although the inequality is for all p ∈ ℬ). The correct version, which is what the proof's second display gives (convexity of ℓ plus (1.23)) and what I re-derived, is: ⟨∂ℓ/∂p(ū,p̄),p-p̄⟩ + m(ū,p) - m(ū,p̄) ≤ 0 for all p ∈ ℬ.

## Binder table (`AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V Z`, `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Normed spaces instead of reflexive Banach (section 14); topology only enters through Gâteaux differentials. Sketch below. |
| `A B`, `hA`, `hB` (convex) | source | (1.13)-(1.14), convexity only; closed/non-empty dropped. |
| `M N : V → Z → ℝ` | source | The book's ℓ and m (renamed). L = M + N. |
| `hM_conv`, `hM_conc` | source | (1.21): ℓ convex in u, concave in p. |
| `Mu'`, `hMu`, `Mp'`, `hMp` | source | (1.21): Gâteaux differentiability of ℓ in each variable, in the book's Definition 5.2 sense (two-sided, total M; see my note in the sibling comparison for Proposition 1.6). |
| `hN_conv`, `hN_conc` | source | (1.22): m convex in u, concave in p. |
| `ubar ∈ A`, `pbar ∈ B` | source | (ū,p̄) ∈ 𝒜×ℬ. |

Proof sketch that the (more general) statement is true, and that the Lean conclusion is the correct form. (⇒, first inequality) For u ∈ A, 0 ≤ [L(ū+λ(u-ū),p̄) - L(ū,p̄)]/λ = [M(ū+λ(u-ū),p̄) - M(ū,p̄)]/λ + [N(ū+λ(u-ū),p̄) - N(ū,p̄)]/λ, and convexity of N gives N(ū+λ(u-ū),p̄) ≤ (1-λ)N(ū,p̄)+λN(u,p̄), so the second quotient is ≤ N(u,p̄)-N(ū,p̄); let λ ↓ 0 to get ⟨Mu',u-ū⟩ + N(u,p̄) - N(ū,p̄) ≥ 0. (⇒, second) symmetric: concavity of N in p gives N(ū,p̄+λ(p-p̄)) ≥ (1-λ)N(ū,p̄)+λN(ū,p), so from L(ū,p̄+λ(p-p̄)) ≤ L(ū,p̄) one gets ⟨Mp',p-p̄⟩ + N(ū,p) - N(ū,p̄) ≤ 0. (⇐) Convexity of M(·,p̄) gives M(u,p̄) - M(ū,p̄) ≥ ⟨Mu',u-ū⟩, hence L(u,p̄) - L(ū,p̄) ≥ the first inequality's left side ≥ 0; concavity of M in p gives M(ū,p) - M(ū,p̄) ≤ ⟨Mp',p-p̄⟩ and so L(ū,p) - L(ū,p̄) ≤ the left side of the second inequality ≤ 0. These give the saddle property (equivalent to the exchange formula by transitivity).

## Constants and witnesses

An iff, with Mu', Mp' the differentials from the hypotheses. Matches (1.23)-(1.24) in their corrected form. The Lean/Statement second inequality has the correct sign (≤ 0) and the correct argument (N(ū,p), not N(u,p̄)). The note's counterexample to the printed (1.24) (ℓ = 0, m(u,p) = -p², at (0,0)) is not one I rely on: with ℓ = 0 the printed (1.24) as I read it asks m(u,p̄) - m(ū,p̄) ≥ 0 for all p, which is independent of p and is the u-condition again, not the p-condition. My own derivation above shows that the p-condition must involve m(ū,p) - m(ū,p̄), as in the Lean.

## Traps

- `fderiv` junk: avoided; explicit differentials.
- Vacuity: satisfiable (M(u,p) = u·p, N(u,p) = |u| - |p| on ℝ×ℝ, as in the note; here N is convex in u and concave in p).
- Restriction of class: none.
- Statement standing alone: 'saddle point of L = M + N' is the standard notion; all symbols defined; LaTeX throughout.
- Mathlib restatement: no (uses the project's `isMinOn_add_iff_mixed_variational_inequality`).
- Errata: printed (1.23) and (1.24) on p. 170, as described above.
- The note's Fidelity section says (1.24) 'prints both a stray u and the wrong sign'; what I could verify from the page image is that the printed (1.24) does not have the p-dependent m-term, which agrees with the substance of the note's claim.

Verdict: PASS

Reasons: the hypotheses and the corrected conclusion match Proposition 1.7, the correct form of the inequalities was re-derived independently above, and the generalisation to normed spaces without semicontinuity is proved by the sketch.
