# Fidelity comparison by codex — 2026-11-24

## Source reconstruction recorded before opening the note or Lean

Source: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, technical Lemma `techlemma` (516–526), following remark (528–537), standing α>0 (420–425), subquadratic γ in (1+1/(d+1),2) (479–493), and Section 10 (1662–1893). For d>2 the technical lemma asserts existence of a threshold α_(γ,d) strictly greater than the displayed rational expression R(d,γ), such that every 0<α<α_(γ,d) admits real λ,ζ,υ,a_υ,b_υ,r,r̃,p,p̃,θ,F,G (and a permissible β₀) satisfying the cited Section 10 constraints. Here 1≤β₀<d/(d−2), 0≤υ≤1<θ, a=(α+1)/(1−υ), b=d(α+1)β₀θ/[(α+1)dυ+θβ₀(d−2)(1−υ)], p>d/2, r=p[d(θ−1)+2]/(2p−d), (b/a)((a−α)/α)>d/2, 0≤ζ≤1, p̃(r̃−1)/r̃>d/2, and reciprocal interpolation formulas for p̃,r̃ hold. Further 0≤λ≤1 and 1/[2(γ−1)r]=λ/γ+(1−λ)/F, 1/[2(γ−1)p]=λ/γ+(1−λ)/G; F/γ=a/α and G/γ=b/α. Both exponents in (7sec10),(8sec10) are <1. The rational expression is

R(d,γ)=[−4(γ−4)²(γ−1)γ²+2d(γ²−2γ−4)(−4+(γ−4)(γ−2)γ)]/[(d−2)(γ−4)(γ−1)γ(−2(γ−4)γ+d(γ²−2γ−4))].

The remark explicitly quantifies over every d>2 and every 1<γ<2, and asserts R(d,γ)>2/(d−2). There is no α premise, no existence witness, and no PDE-data dependence. Dimensions are integer in the PDE convention but this displayed rational inequality is algebraic.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Source or justification |
|---|---|---|
| d : ℝ | ruled | Owner decision of 19 November 2026, recorded in docs/drafts/2026-11-18-gpsm-lemma-2-1.md §8: Theorems A/B use real d. Also plan.md section 14: arithmetic generality, independently checked below. |
| γ : ℝ | source | Hamiltonian growth exponent; local remark explicitly ranges over (1,2). |
| hd : 2 < d | source | Lemma and remark. |
| hγ₁ : 1 < γ | source | Explicit range in the remark. |
| hγ₂ : γ < 2 | source | Explicit range in the remark. |

## Source → note → Lean

Verdict: PASS

The rational function `threshold d γ` is the printed expression, with the argument order d,γ only a naming convention. The note explicitly discloses real d. The public proof declaration and independent challenge have the same five binders and the same strict inequality. The challenge's definition and `Spec/Definitions.lean` copy were compared textually and are identical. The bibliography key `gomesTimeDependentMeanFieldGames2015` identifies the supplied subquadratic article (CPDE 40 (2015), 40–76); the remark is present immediately after `techlemma` in its supplied TeX. The note's line numbers are approximate but the label and displayed expression identify it unambiguously.

## Independent proof and dependency check

Set s=4+2γ−γ² and D=d s−2γ(4−γ). Then s>4, while 2γ(4−γ)=8−2(γ−2)²<8, hence D>4d−8>0. Direct common-denominator expansion gives

T−2/(d−2) = 2d(2−γ)²s / [γ(d−2)(4−γ)(γ−1)D].

All numerator and denominator factors are strictly positive. This proves the assertion for real d>2, independently of integer dimension or any PDE result; it is useful for the parameter estimates. There are no existential constants or witnesses whose dependence could drift. For a satisfiable numerical instance take d=3, γ=3/2; the inequality gives T=346/135>2. The exclusions γ=1,γ=2 and d=2 are justified by poles or loss of the strict gap, rather than dropping a usable endpoint.

## Definitions, junk values, and remaining checks

Body: PASS — threshold is the printed rational expression. Carrier/type: PASS on d>2,1<γ<2; extending a formula to all reals does not use its junk values here. Representatives: PASS — scalar arithmetic has no quotient representatives. Characterization: PASS — equality of the expanded rational expressions was checked by their factors. Arbitrary choice: PASS — no `Classical.choose` or fallback. The denominator of the printed T is (d−2)(4−γ)(γ−1)γD>0 after cancelling its two negative factors, so both divisions in the theorem are genuine. No integral, derivative, compact support, scalar duality or L¹ compactness is involved. The target is exactly the source remark, stated readably as a real inequality.

Mechanical warning from the read-only coherence run: this note is proved but task `GPSM15-THRESHOLD-REMARK` is still open. That is a workflow inconsistency, not an added premise or weaker conclusion. No argument-free `Prop` warning concerns this declaration. No other system's comparison or seeded fixture was read; no build or audit-record mutation was performed.
