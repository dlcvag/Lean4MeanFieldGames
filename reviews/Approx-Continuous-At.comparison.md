# Fidelity comparison: Approx-Continuous-At

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/books/foundations/EvansGariepy2015.pdf, section 1.7.2, Definitions 1.27 and 1.29, printed pp. 56–58. For arbitrary f:R^n -> R^m and x:R^n, approximate continuity means ap lim_{y->x} f(y)=f(x). Approximate limit l means that for every epsilon>0 the Lebesgue density at x of {y: norm(f(y)-l)>=epsilon} is zero: limit as r decreases to zero of the measure inside B(x,r), divided by the volume of that ball, is zero. The definition itself imposes no global integrability or measurability hypothesis. Values at x matter.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| n : ℕ | standing | Finite Euclidean domain dimension, including the harmless singleton endpoint. |
| m : ℕ | standing | Finite Euclidean target dimension. |
| f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) | source | Arbitrary function; no measurability assumption in the source definition. |
| x : EuclideanSpace ℝ (Fin n) | source | Point at which the approximate limit is tested. |
| l = f x in HasApproxLimit | source | The prescribed limit is the actual point value. |
| ε : ℝ in HasApproxLimit | source | Every error threshold. |
| 0 < ε | source | Positive thresholds only. |
| r : ℝ in the density map | source | Radius tending to zero through positive values. |
| y : EuclideanSpace ℝ (Fin n) | source | Point in the measured bad set. |

## Comparison and checks

Source → note → Lean: the Statement correctly gives approximate limit equal to f(x). `ApproxContinuousAt` at `lean/AnalysisBase/Spec/Lp/Approximate.lean:44` unfolds to `HasApproxLimit f x (f x)`, whose density uses exactly the non-strict bad-set inequality in the note. The Fidelity prose incorrectly refers to Definition 1.28 for approximate limits and says the source uses r^n: the checked source uses Definition 1.27 and the volume of the open ball. These bibliographic/descriptive errors do not alter the Statement or its Lean meaning.

Definition verdicts: body PASS; carrier PASS; representative independence PASS in the appropriate pointwise sense; characterization PASS; arbitrary-choice check PASS. Open and closed balls differ by a Lebesgue-null sphere for positive radii, so intersecting either with any bad set gives the same outer measure. No measurability of that set is required. The denominator is finite and strictly positive for r>0. In dimension zero it is one and the bad set for f(x) is empty, so the definition is also the ordinary singleton behavior.

A.e. modification away from x preserves the density condition, but changing f(x) can change approximate continuity at x; that is also true in the source and is not a defect. For example f=0 except f(0)=1 is not approximately continuous at zero in positive dimension. Constant functions satisfy the predicate, while a jump at its interface fails, so it is not universally true. There are no derivatives or integrals and no totalized denominator on the limiting filter. The use of ENNReal expresses outer-measure ratios, not an unjustified finite integral. No compact-support, duality or L1 compactness trap arises.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the definition matches Definition 1.29; the note has a nonblocking citation-description error in Fidelity.
