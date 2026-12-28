# ConcaveOn-Log-Rpow: Claude fidelity audit

Verdict: PASS. The second declaration states GPV Lemma 9.3 under the source's standing p > 1. It strengthens the conclusion with A < 1, which the source's proof gives and Lemma 9.4 uses. The assigned declaration is the closed-ray form, for p ≥ 1, which the source's proof also establishes, and it is true as written. No rpow junk arises, because log z ≥ 0 on both sets.

Auditor: Claude (Anthropic seat). Lean: `AnalysisBase.Lp.concaveOn_Ici_log_rpow` (assigned) and `AnalysisBase.Lp.exists_pos_concaveOn_log_rpow` (also listed by the note, checked too). Challenge: `Challenges.AnalysisBase.Lp.RegularityInequalities`.

## Premises from the source

Source: Gomes, Pimentel, Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), `literature/books/GomesPimentelVoskanyan2016.pdf`, printed p. 84 (text extracted with pdftotext).

- Standing: Lemma 9.2 immediately before fixes p > 1, and Lemma 9.3 uses the same p ("A = A(p)").
- Lemma 9.3: there exists 0 < A = A(p) such that (ln z)^p is a concave function of z for z > 1/A.
- Proof: [(ln z)^p]'' = p (ln z)^{p−2} z^{−2} [p − 1 − ln z] < 0 for z > e^{p−1}, so set A = e^{1−p}.
- Use in Lemma 9.4: "for every 0 < A < 1. By choosing A as in Lemma 9.3", so A < 1 is used. Ψ(z) = (ln z)^p for z ≥ 1/A, extended linearly, so the closed ray is needed.
- Quantifiers: ∀ p > 1 ∃ A > 0 (depending on p only) such that the function is concave on (1/A, ∞).

## Source against note

- Second bullet: exactly Lemma 9.3, plus A < 1. That addition strengthens the conclusion, is true because e^{1−p} < 1 for p > 1, and is what Lemma 9.4 needs.
- First bullet: concavity on the closed ray [e^{p−1}, ∞) for p ≥ 1. This is a mild generalization (p = 1 and the left endpoint). Proof sketch: on (e^{p−1}, ∞), ln z > p − 1 ≥ 0, and the second derivative above is ≤ 0, so the function is concave on the open ray. Since it is continuous on the closed ray (ln z ≥ 0 there, so rpow is continuous), concavity extends to the closure. For p = 1 it is ln z on [1, ∞), which is concave. The Fidelity section records the use (Jensen in Lemma 9.4). Its remark that p < 0 fails is correct: (ln z)^{−1} is convex on (1, ∞).

## Note against Lean

Lean (`lean/AnalysisBase/Lp/RegularityInequalities.lean:127`, `:193`) and the challenge (`Challenges/AnalysisBase/Lp/RegularityInequalities.lean:29`, `:33`) are identical.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `p : ℝ` | source | Real exponent p of Lemmas 9.2–9.3 |
| `hp : 1 ≤ p` (closed-ray form) | standing | The source's standing p > 1, weakened to p ≥ 1. The weaker hypothesis is true by the proof sketch above, so it loses nothing |
| `hp : 1 < p` (existence form) | standing | p > 1 from Lemma 9.2 |

Conclusions:
- `ConcaveOn ℝ (Set.Ici (Real.exp (p - 1))) (fun z => Real.log z ^ p)`.
- `∃ A, 0 < A ∧ A < 1 ∧ ConcaveOn ℝ {z | z > 1 / A} (fun z => Real.log z ^ p)`.

`ConcaveOn` includes convexity of the set, which holds for both rays.

## Vacuity, junk values, readability

- `Real.rpow` with a negative base takes a junk value, but on both sets z ≥ e^{p−1} ≥ 1, so log z ≥ 0 and rpow is the genuine power. Division 1/A has A > 0.
- `Real.log` is the junk value log|z| at z ≤ 0, but z > 0 on both sets.
- The Statement is true as mathematics.

## Constants and witnesses

A depends on p only (A = e^{1−p} in the proof), as in the source "A = A(p)".

## Mechanical warnings

None.
