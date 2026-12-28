# Fidelity comparison by codex — 2026-11-24

## Source reconstruction recorded before opening the note or Lean

Source: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, technical Lemma `techlemma` (516–526), following remark (528–537), standing α>0 (420–425), subquadratic γ in (1+1/(d+1),2) (479–493), and Section 10 (1662–1893). For d>2 the technical lemma asserts existence of a threshold α_(γ,d) strictly greater than the displayed rational expression R(d,γ), such that every 0<α<α_(γ,d) admits real λ,ζ,υ,a_υ,b_υ,r,r̃,p,p̃,θ,F,G (and a permissible β₀) satisfying the cited Section 10 constraints. Here 1≤β₀<d/(d−2), 0≤υ≤1<θ, a=(α+1)/(1−υ), b=d(α+1)β₀θ/[(α+1)dυ+θβ₀(d−2)(1−υ)], p>d/2, r=p[d(θ−1)+2]/(2p−d), (b/a)((a−α)/α)>d/2, 0≤ζ≤1, p̃(r̃−1)/r̃>d/2, and reciprocal interpolation formulas for p̃,r̃ hold. Further 0≤λ≤1 and 1/[2(γ−1)r]=λ/γ+(1−λ)/F, 1/[2(γ−1)p]=λ/γ+(1−λ)/G; F/γ=a/α and G/γ=b/α. Both exponents in (7sec10),(8sec10) are <1. The rational expression is

R(d,γ)=[−4(γ−4)²(γ−1)γ²+2d(γ²−2γ−4)(−4+(γ−4)(γ−2)γ)]/[(d−2)(γ−4)(γ−1)γ(−2(γ−4)γ+d(γ²−2γ−4))].

Source witnesses depend only on d,γ,α. The statement is an algebraic feasibility lemma, not the PDE existence result. Its literal source claims a threshold strictly larger than R; using R itself is a weaker sufficient-range consequence and must be disclosed. The γ-range of the following rational inequality is explicitly the larger interval (1,2).


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Source or justification |
|---|---|---|
| d : ℝ | ruled | Owner decision of 19 November 2026, recorded in docs/drafts/2026-11-18-gpsm-lemma-2-1.md §8: Theorems A/B use real d. Also plan.md section 14: arithmetic generality, independently checked below. |
| γ : ℝ | source | Growth exponent. |
| α : ℝ | source | Coupling exponent. |
| hd : 2 < d | source | Lemma 2.1. |
| hγ₁ : 1 < γ | ruled | Owner decision selecting Theorem A in docs/drafts/2026-11-18-gpsm-lemma-2-1.md §8, with its displayed broader range; independently verified algebraic argument below (plan.md section 14). |
| hγ₂ : γ < 2 | standing | Assumption A7. |
| hα : 0 < α | standing | Assumption A4, g(m)=m^α. |
| h : α < threshold d γ | ruled | Owner decision selecting Theorem A on 19 November 2026 (docs/drafts/2026-11-18-gpsm-lemma-2-1.md §8); plan.md §7 restricted-statements ruling. Statement and Fidelity explicitly disclose the α<T restriction. |
| Admissible existential β₀ : ℝ | standing | Section 10 fixes its admissible β₀ range; the selected statement chooses it with the other exponents. |
| Admissible existential lam (λ) : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential ζ : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential υ : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential θ : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential a (a_υ) : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential b (b_υ) : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential r : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential r′ (r̃) : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential p : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential p′ (p̃) : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential F : ℝ | source | Parameter listed by Lemma 2.1. |
| Admissible existential G : ℝ | source | Parameter listed by Lemma 2.1. |
| 1 ≤ β₀ | standing | Opening of Section 10. |
| β₀ < d/(d−2) | standing | Opening of Section 10, 2*/2=d/(d−2). |
| 0 ≤ υ | source | (35). |
| υ < 1 | ruled | Owner decision selecting Theorem A/definition in docs/drafts/2026-11-18-gpsm-lemma-2-1.md §8; υ=1 gives undefined a in print and contradicts (38) with Lean a=0. |
| 1 < θ | source | (35). |
| b = d(α+1)β₀θ/((α+1)dυ+θβ₀(d−2)(1−υ)) | source | (36). |
| a = (α+1)/(1−υ) | source | (36). |
| d/2 < p | source | (37). |
| r = p(d(θ−1)+2)/(2p−d) | source | (37). |
| d/2 < (b/a)((a−α)/α) | source | (38). |
| 0 ≤ ζ | source | (39). |
| ζ ≤ 1 | source | (39). |
| d/2 < p′(r′−1)/r′ | source | (39). |
| 1/p′ = (1−ζ)/((1+1/α)d/(d−2))+ζ/(b/α) | source | (40). |
| 1/r′ = (1−ζ)/(1+1/α)+ζ/(a/α) | source | (41). |
| 0 ≤ lam | source | (42). |
| lam ≤ 1 | source | (42). |
| 1/(2(γ−1)r)=lam/γ+(1−lam)/F | source | (42). |
| 1/(2(γ−1)p)=lam/γ+(1−lam)/G | source | (43). |
| F/γ=a/α | source | (45). |
| G/γ=b/α | source | (46). |
| (1−lam)(γ−1)(4ζ−γζ)/(2−γ) · rυα(1−1/θ)/(β₀(θ−1)) < 1 | source | (49). |
| (1−lam)(γ−1)(2+γζ)/γ · rυα(1−1/θ)/(β₀(θ−1)) < 1 | source | (50). |

## Source → note → Lean

Verdict: PASS

This passes as the expressly limited α<T statement selected by the owner, not as full coverage of printed Lemma 2.1. The source says there exists an α* strictly above T; the note's Statement gives α<T and its Fidelity says the stronger claim is not formalized. That satisfies plan.md §7's rule for restricted statements, and the 19 November decision recorded in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md` §8 explicitly selects Theorems A and B. No claim about α=T or the interval beyond T is being certified.

The note's admissibility link expands to every source constraint in the table. β₀ is a permissible parameter of Section 10, chosen along with the others in the owner's selected statement; the source's existence lemma omits it from its list. This reading is disclosed by the dependency note and the recorded selection. υ<1 is also disclosed; at υ=1 the finite-exponent formula is undefined in the source, and Lean's a=0 would violate (38), so the restriction discards no finite witness under these premises. The weaker lower bound γ>1 rather than A7's γ>1+1/(d+1) is explicitly disclosed and verified below. Public production and challenge signatures match. Their `threshold` and `Admissible` definitions were compared textually and are identical.

The bibliography key `gomesTimeDependentMeanFieldGames2015` matches the supplied CPDE paper. The proof relies on the printed algebraic constraints, not the absent thesis or the source's Mathematica computation. The existing misprint list records the discrepancy between the proof and statement of `cor2sec10`; the target faithfully uses the printed conditions (49),(50), as its note says, without silently repairing that earlier estimate. This audit certifies the numerical feasibility lemma only, not that every PDE estimate leading to those constraints is correct.

## Independent proof sketch for the generalized arithmetic statement

No step below uses that d is an integer or γ>1+1/(d+1). Put c=2(γ−1)/γ∈(0,1), ρ_b=2(2−γ)/(γ(4−γ))∈(0,2/3), and A=α.

If A(d−2)<2, set λ=ζ=υ=0, β₀=1, a=A+1, b=d(A+1)/(d−2), θ=2(A+1)/(cAd), r=(A+1)/(cA), p=d(A+1)/(cA(d−2)), r′=(A+1)/A, p′=d(A+1)/(A(d−2)), F=γ(A+1)/A and G=γd(A+1)/(A(d−2)). Substitution gives all interpolation identities; θ>1 and both conditions (38),(39) reduce to A(d−2)<2. The final two exponents vanish.

Otherwise use λ=0, ζ=1. Given positive ρ,σ, set W=d−2+dρ, υ=1−(A+1)σ, θ=(2−cAdρσ)/(cAdσ), β₀=υ/(θρσ), a=1/σ, b=d/(σW), r=1/(cAσ), p=d/(cAσW), r′=a/A, p′=b/A, F=γa/A and G=γb/A. The interpolation identities follow by substitution. The remaining inequalities are exactly: ρ<ρ_b, σ<min(2/[Ad(1+ρ)],1/(A+1)), and

(d−2)(1−(A+1)σ)cA < ρ(2−cAdρσ) ≤ d(1−(A+1)σ)cA.

The first inequality enforces β₀<d/(d−2), the second β₀≥1. The bound ρ<ρ_b implies both (49) and (50). If cA(d−2)/2<ρ_b, choose ρ=cA(d−2)/2 and σ=1/[d(A+1)]; the displayed bounds follow from ρ<2/3 and d>2.

In the remaining case define

Q(ρ)=2d(1−c)ρ²+d(2−cA(d−2))ρ−c(d−2)(A(d−2)−2).

Expanding the printed formula shows A<T iff Q(ρ_b)>0. By continuity choose 0<ρ<ρ_b≤cA(d−2)/2 with Q(ρ)>0. The lower endpoint

L=[(d−2)cA−2ρ]/[cA((d−2)(A+1)−dρ²)]

is positive. It lies strictly below each of 2/[Ad(1+ρ)], 1/(A+1), and U=[dcA−2ρ]/[cA(d(A+1)−dρ²)]. The first comparison reduces to Q>0. For the other two, cross multiplication reduces them to dcAρ<2(A+1); this follows from Q>0 and 0<ρ<1 by expansion into positive terms (equivalently, writing N=2(d−2)−2dρ²+2dρ(1+ρ)/c, Q/c=N−A(d−2)(d(1+ρ)−2), the identity

2(d−2)(d(1+ρ)−2)−(ρcd−2)N
=2d[(d−2)(1−ρ²)(1+ρ(1−c))+2ρ((1−ρ)+(1−c)((1+ρ)/c−ρ²))]

is positive). Choose σ strictly between L and the minimum of those three upper endpoints. This supplies all required finite witnesses. This proof explains the real-d and broader γ generality allowed in the recorded statement; it is algebraic parameter work serving the identified MFG estimate, rather than a change to the geometry of the PDE.

## Nonvacuity, definitions, and junk values

For d=3,γ=3/2,A=1 the case-zero witnesses are β₀=1,λ=ζ=υ=0,θ=2,a=2,b=6,r=3,r′=2,p=9,p′=6,F=3,G=9. Thus the hypotheses and entire conclusion are simultaneously satisfiable. Every witness may depend on d,γ,A only; no hidden PDE datum or uniform constant is involved.

Definition body: PASS on the theorem's domain — all listed formulas are retained. Carrier/type: PASS — these are real, finite exponent parameters. Representative independence: PASS — no quotients of functions occur. Characterization: PASS for the explicitly selected finite-parameter reading, not a claim about full Lemma 2.1's threshold. Arbitrary choice: PASS — the predicate is existential and contains no choice-based fallback.

In any `Admissible` witness under the theorem's premises, a=(A+1)/(1−υ)>A, b>0, p>d/2>1 and r=p(d(θ−1)+2)/(2p−d)>1. The reciprocal of b is the convex combination (1−υ)/(d(A+1)/(d−2))+υ/(θβ₀), so b>1. Condition (38) implies b/A>1. The reciprocal formulas then force p′,r′>1, and F=γa/A,G=γb/A>1. Hence all denominators in the definition are nonzero, including those of the reciprocal equations; λ=1 cannot create a false solution because its remaining positive interpolation identities still constrain r,p. The threshold denominator is positive after its two negative factors cancel, by D=d(4+2γ−γ²)−2γ(4−γ)>0. No integral or derivative can collapse to a junk zero. The exclusions at α=0,γ=1,γ=2,d=2 have mathematical reasons; α=T is outside this expressly limited result. Known compact-support, duality, vector-target and L¹ compactness traps do not arise.

Mechanical warning from the read-only coherence run: the note is proved but task `GPSM15-PARAMETER-LEMMA` remains open. This affects workflow bookkeeping, not fidelity. No argument-free `Prop` warning concerns this statement. No other comparison or seeded fixture was read and no audit record was changed.
