# Fidelity comparison: Slater-Iff-Polar-Cone-Anticoercivity

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: EkelandTemam1999.pdf, VI §4.2 Lemma 4.4, pp.184–185 (PDF199–200); III §5 pp.63,66.

For a fixed value y=B(u₀) in Y and the closed convex positive cone C, the qualification -y∈int C is equivalent to p*(y)→-∞ for p*∈C*, ||p*||→∞. The polar convention is C*={p*:p*(c)≥0 for all c∈C}, as III(5.7) confirms. The limit is uniform over all such p*, not merely each ray. Earlier optimization assumptions concern obtaining a saddle point; this geometric equivalence concerns y alone.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| V : Type* | ruled | plan.md section 14; only the fixed value B(u₀) is used, as proved below. |
| Y : Type* | standing | Real ambient normed space for the dual norm. |
| [NormedAddCommGroup Y] | standing | Normed-space setting of the anti-coercivity assertion. |
| [NormedSpace ℝ Y] | standing | Real scalar duality and cones. |
| C : Set Y | source | Explicit source data or assumption. |
| B : V → Y | ruled | plan.md section 14; no regularity of B enters this pointwise geometric equivalence; proof below. |
| u₀ : V | source | Explicit source data or assumption. |
| hC_ne : C.Nonempty | standing | The positive cone contains zero. |
| hC_closed : IsClosed C | source | Explicit source data or assumption. |
| hC_conv : Convex ℝ C | source | Explicit source data or assumption. |
| hC_cone : ∀ y∈C, ∀ t≥0, t•y∈C | source | Explicit source data or assumption. |
| y : Y and y∈C in cone scaling | source | Explicit source data or assumption. |
| t : ℝ and 0≤t in cone scaling | source | Explicit source data or assumption. |
| pStar : StrongDual ℝ Y in evaluation and source filter | source | Explicit source data or assumption. |
| y : Y and y∈C in the polar definition | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: the positive-dual convention agrees with III(5.7); using ≤0 there would reverse the result. The limit is a uniform norm-at-infinity limit along the cone, exactly as VI(4.21), not a statement only along each fixed ray. The earlier optimization setup supplies B,u₀, but the equivalence uses only y=B(u₀); its proof does not use a minimizer, convexity of B, or a functional J. Removing that unused optimization data serves cone constraints and is justified by the argument below, under §14. Similarly no pointedness, reflexivity or completeness is needed for this separation argument.

Own proof of the normed-space formulation: write y=B(u₀). If ball(−y,r)⊆C, positivity on C bounds p*(y)≤−(r/2)||p*|| for every p* in the polar. Conversely the asserted limit gives R>0 with p*(y)≤−1 whenever p*∈C* and ||p*||≥R. Scaling any nonzero q∈C* to norm R gives q(−y)≥||q||/R. Therefore for ||w||<1/R every q∈C* has q(−y+w)≥0. The closed-convex-cone separation/bipolar theorem implies −y+w∈C, hence −y is interior. Hahn–Banach separation holds in any real normed space, including an incomplete one. This proves the claimed generality independently, without imported conclusions as premises.

Note → Lean: implementation line 1134 and challenge line 42 agree. `comap norm atTop ⊓ principal CStar` means eventually all polar functionals with sufficiently large norm; `atBot` means below every real threshold. Constants r and R in the proof may depend on C and y, and thresholds depend on the desired output bound; the theorem asserts no uniform rate.

Vacuity and degeneracy: C=Y has C*={0}; the source filter is bottom, but −y is always interior as well, so the equivalence handles the degenerate case correctly and the note explicitly explains it. For a proper nonempty closed cone, separation produces a nonzero polar functional and all positive multiples, so the norm-at-infinity filter is non-bottom. For Y=ℝ, C=[0,∞), B(u₀)=−1 both sides hold nontrivially; B(u₀)=0 makes both sides false, confirming the strict interior and sign. There is no project-specific bundle, junk integral, derivative or representative. The full iff is retained; none of the four unrelated traps applies.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

