# Fidelity comparison by codex — 2026-11-24

## Source reconstruction recorded before opening the note or Lean

Source: `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, Lemma `techlemma` (1304–1325), definitions (442–450), and standing α>0 in Assumption `ag2` (333–341). For every d>2, 0≤μ<1, and 0<α<2/[d(1+μ)−2], there exist β₀ in [1,d(1+μ)/(d(1+μ)−2)), θ>1, θ̃>1, and υ,υ̃ in [0,1]. Put r_θ=[d(θ−1)+2]/2 and p_(υ,θ)=θβ₀/[(θ+υ−θυ)α], with corresponding tilded quantities. The conclusion is p>d, p̃>d/2, and [2(1+μ)α/((1−μ)β₀)](r_θυ/θ+r_θ̃υ̃/θ̃)<1. All chosen parameters may depend on d,μ,α; there are no Hamiltonian or PDE-solution premises in this numerical feasibility lemma. The source explicitly includes μ=0. Positive α is a standing assumption despite omission in the local displayed lemma; it makes p finite and meaningful.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Source or justification |
|---|---|---|
| d : ℝ | ruled | plan.md section 14 permits readable useful generality; this is a real arithmetic parameter lemma, with an independent proof below using only d>2. |
| μ : ℝ | source | Lemma 7.2. |
| α : ℝ | source | Coupling exponent. |
| hd : 2 < d | source | Lemma 7.2. |
| hμ₀ : 0 ≤ μ | source | Lemma 7.2, including μ=0. |
| hμ₁ : μ < 1 | source | Lemma 7.2. |
| hα₀ : 0 < α | standing | Assumption A4, g(m)=m^α. |
| hα : α < 2/(d(1+μ)−2) | source | Lemma 7.2, alfacond. |
| Existential β₀ : ℝ | source | Lemma 7.2 parameter witness. |
| Existential θ : ℝ | source | Lemma 7.2 parameter witness. |
| Existential θ′ : ℝ | source | Lemma 7.2 parameter witness. |
| Existential υ : ℝ | source | Lemma 7.2 parameter witness. |
| Existential υ′ : ℝ | source | Lemma 7.2 parameter witness. |
| 1 ≤ β₀ | source | Lower endpoint included. |
| β₀ < d(1+μ)/(d(1+μ)−2) | source | Upper endpoint excluded. |
| 1 < θ | source | Strict lower bound. |
| 1 < θ′ | source | Strict lower bound. |
| 0 ≤ υ | source | Endpoint included. |
| υ ≤ 1 | source | Endpoint included. |
| 0 ≤ υ′ | source | Endpoint included. |
| υ′ ≤ 1 | source | Endpoint included. |
| d < θβ₀/(θ+υ−θυ)/α | source | p>d, with formula (8) expanded. |
| d/2 < θ′β₀/(θ′+υ′−θ′υ′)/α | source | p̃>d/2, with formula (8) expanded. |
| 2(1+μ)α/((1−μ)β₀) · ((d(θ−1)+2)υ/(2θ)+(d(θ′−1)+2)υ′/(2θ′)) < 1 | source | eq:eq1sec12, with formula (7) expanded. |

## Source → note → Lean

Verdict: PASS

The note writes out the source's r and p definitions and every bound, including the allowed endpoint μ=0. Both the independently stated challenge and production target have exactly this quantifier order and these inequalities. Repeated division by (θ+υ−θυ) and α is the displayed division by their product. The standing α>0 is explicitly and correctly restored: it is A4, not an extra PDE hypothesis. The note explicitly discloses real d; the proof below establishes the useful scalar arithmetic generalization. No solution, analytic estimate, or closure conclusion has been assumed.

The bibliography key `gomesTimedependentMeanfieldGames2016a` is the supplied ESAIM article (2016, 22(2), 562–580). Its supplied `super-April2015.tex` includes this lemma and the cited r,p formulas. The proof's `0<μ` text does not remove μ=0 from the statement. The existing misprint file records that typo, Latin v/Greek υ, ν/υ, and the strict-versus-nonstrict intermediate inequality; none is silently used to strengthen a hypothesis here.

## Independent proof sketch and witness dependence

Let M=1+μ∈[1,2), w=α(dM−2)∈(0,2). Choose θ′=2. It is enough to find θ>1, υ,υ′∈[0,1] with S w<Mθ, (υ+υ′)w<2−M, where S=θ+υ−θυ. The following choices work:

- w≤2−M: θ=2, υ=1/2, υ′=1/4. Then Sw=3w/2<2M and (υ+υ′)w≤3(2−M)/4<2−M.
- 2−M<w≤M: θ=2, υ=(2−M)/(2w), υ′=(2−M)/(4w). Then Sw=2w−(2−M)/2<2M and (υ+υ′)w=3(2−M)/4.
- M<w<2: υ=(w+2−2M)/(2w), υ′=(2−w)/(4w), θ=1+(w+2−2M)/(2−w). Then Mθ−Sw=(2−w)/2>0 and (υ+υ′)w=(w+6−4M)/4<2−M.

The specified values lie in the stated intervals by M≥1 and 0<w<2. Let S′=θ′+υ′−θ′υ′ and E=[d(θ−1)+2]υ/(2θ)+[d(θ′−1)+2]υ′/(2θ′). Then S′≤θ′ and 2E≤d(υ+υ′), since d>2. All four numbers

(dM−2)/(dM), Sw/(Mθ), S′w/(2Mθ′), 2Ew/((2−M)d)

are strictly below 1. Choose λ strictly above their maximum and below 1, and set β₀=dMλ/(dM−2). The first lower bound gives β₀>1; the next two give p>d,p̃>d/2; the fourth gives the closing exponent <1. This works for every real d>2, including μ=0, and all witnesses depend only on d,μ,α as in the source. There is no uniformity claim over these parameters.

## Nonvacuity, definitions, and junk values

For example d=3,μ=0,α=1/4 admit β₀=2,θ=θ′=2,υ=υ′=0. Then p=p̃=8, β₀∈[1,3), and the closing exponent is 0. No circular existence assumption is present. The theorem has no project-defined structures or hidden predicates: every conclusion conjunct is in the table.

Formula bodies: PASS — precisely (7),(8) and the closing exponent. Carriers/types: PASS — real scalar exponents, with the explicit generalization verified above. Representatives: PASS — no quotient representatives. Characterization: PASS — all source inequalities, not just a subset, are imposed. Arbitrary choice: PASS — existential witnesses, no zero fallback or `Classical.choose` definition. Since θ(1−υ)+υ≥1 and similarly for θ′, interpolation denominators stay positive even at υ=1; α>0,1−μ>0,β₀≥1 and d(1+μ)−2>0 eliminate every other zero denominator. No integration, differentiation, scalar duality, compact support, Banach target or L¹ subsequence issue arises. The statement is a numerical lemma, explicitly identified as such, and faithfully supplies the full conclusion of that lemma rather than a substitute for PDE existence.

Mechanical warning from the read-only coherence run: the note is proved but task `GPSM16-PARAMETER-LEMMA` remains open. This is a bookkeeping issue. No argument-free `Prop` warning concerns this target. No other system's comparison or seeded fixture was read; no compilation or audit-record mutation was performed.
