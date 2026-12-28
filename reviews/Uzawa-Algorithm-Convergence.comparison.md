# Fidelity comparison: Uzawa-Algorithm-Convergence

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

Ekeland–Témam, Convex Analysis and Variational Problems (1999), VII §1.1, printed pp. 186–190, visually checked in literature/books/foundations/EkelandTemam1999.pdf, PDF pp. 201–205. V,Z are Hilbert spaces; A⊆V and B⊆Z are nonempty closed convex sets; B is bounded. L(u,p)=J(u)+⟨p,Φ(u)⟩. J is Gâteaux differentiable, with ⟨J′(u)−J′(v),u−v⟩≥α‖u−v‖² for all u,v∈A and α>0. For each p∈B, u↦⟨p,Φ(u)⟩ is convex and l.s.c.; Φ is Lipschitz with constant c. Equation (1.9) prints a squared norm, but (1.12), the word Lipschitz, and the convergence proof use the first power. Lemma 1.2 supplies a saddle point (ū,p̄). Start with arbitrary p⁰∈B, choose each uⁿ minimizing L(·,pⁿ) on A, and pⁿ⁺¹=P_B(pⁿ+ρₙΦ(uⁿ)). If 0<ρmin≤ρₙ≤ρmax and c²ρmax<2α, then uⁿ→ū strongly. Proof (1.31) uses a uniform positive β≤2αρₙ−c²ρₙ²; no convergence of pⁿ or rate independent of the data is asserted.

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | ruled | plan.md section 14 functional-analysis/target-space rule; normed primal space suffices by the proof below. |
| Z | ruled | plan.md section 14 target-space rule; inner-product dual space suffices when projections are supplied. |
| [NormedAddCommGroup V] | typing | Normed primal structure. |
| [NormedSpace ℝ V] | typing | Real primal vector space. |
| [NormedAddCommGroup Z] | typing | Normed dual structure. |
| [InnerProductSpace ℝ Z] | standing | Source dual Hilbert geometry; completeness is unnecessary for supplied projections. |
| A | source | Primal constraint set. |
| B | source | Dual constraint set. |
| hA_conv | source | Convexity of A. |
| hB_conv | source | Convexity of B. |
| J | source | Primal objective, with ambient values for directional derivatives. |
| J' | source | Gâteaux differential in the continuous dual. |
| Φ | source | Coupling map. |
| hJ_deriv | source | Gâteaux derivative at every point of A in every ambient direction; source I §5.2 definition checked separately below. |
| u in hJ_deriv | source | Every differentiation point in A. |
| u∈A in hJ_deriv | source | Every differentiation point in A. |
| w in hJ_deriv | source | Every vector direction. |
| t in hJ_deriv path | typing | Real directional parameter. |
| α | source | Strong monotonicity constant. |
| c | source | Lipschitz bound. |
| hα | source | Strictly positive α. |
| hJ_mono | source | (1.7), every u,v∈A. |
| u in hJ_mono | source | Universal points compared by monotonicity. |
| u∈A in hJ_mono | source | Universal points compared by monotonicity. |
| v in hJ_mono | source | Universal points compared by monotonicity. |
| v∈A in hJ_mono | source | Universal points compared by monotonicity. |
| hΦ_conv | source | Convex coupling, (1.8). |
| p in hΦ_conv | source | All dual multipliers. |
| p∈B in hΦ_conv | source | All dual multipliers. |
| hΦ_lip | source | Lipschitz condition; corrected reading of (1.9) confirmed by (1.12). |
| u in hΦ_lip | source | All pairs in A. |
| u∈A in hΦ_lip | source | All pairs in A. |
| v in hΦ_lip | source | All pairs in A. |
| v∈A in hΦ_lip | source | All pairs in A. |
| u_bar | source | Saddle primal component. |
| hu_bar | source | Membership in A. |
| p_bar | source | Saddle dual component. |
| hp_bar | source | Membership in B. |
| hsaddle | source | Saddle inequalities (1.14)–(1.15), established in source Lemma 1.2. |
| v in IsSaddlePointOn | source | All competitors; predicate has no extra project fields. |
| v∈A in IsSaddlePointOn | source | All competitors; predicate has no extra project fields. |
| q in IsSaddlePointOn | source | All competitors; predicate has no extra project fields. |
| q∈B in IsSaddlePointOn | source | All competitors; predicate has no extra project fields. |
| u:ℕ→V | source | Primal iterates. |
| p:ℕ→Z | source | Dual iterates, including arbitrary p₀. |
| ρ:ℕ→ℝ | source | Step sequence. |
| ρ_min | source | Uniform lower step bound. |
| ρ_max | source | Uniform upper step bound. |
| hρ_min | source | Positive lower bound, (1.23). |
| hρ_bounds | source | Both bounds for every n. |
| hρ_max | source | Division-free form of (1.31). |
| hu_mem | source | Every primal iterate is admissible. |
| hu_min | source | Exact minimization (1.20). |
| v in hu_min | source | Every primal competitor. |
| v∈A in hu_min | source | Every primal competitor. |
| hp_mem | source | All dual iterates in B. |
| hp_proj | source | Metric projection (1.21), not merely membership. |
| q in hp_proj | source | Every dual competitor. |
| q∈B in hp_proj | source | Every dual competitor. |
| n in hρ_bounds | source | Every natural index; shifting the source start index is immaterial. |
| n in hu_mem | source | Every natural index; shifting the source start index is immaterial. |
| n in hu_min | source | Every natural index; shifting the source start index is immaterial. |
| n in hp_mem | source | Every natural index; shifting the source start index is immaterial. |
| n in hp_proj | source | Every natural index; shifting the source start index is immaterial. |
| n in convergence filter | source | Every natural index; shifting the source start index is immaterial. |

## Comparison and adversarial checks

Inspected actual implementation Uzawa.lean:365 and challenge :39; signatures agree. StrongDual is a continuous-linear functional, not an unqualified algebraic dual. IsSaddlePointOn expands to L(ū,q)≤L(v,p̄) for all v∈A,q∈B, which is equivalent to the two source saddle inequalities because hu_bar,hp_bar are explicit. Projection membership is separately supplied by hp_mem. No project structure hides an additional hypothesis.

Source convention follow-up: visually checked Ekeland–Témam I §5.2, Definition 5.2, printed p. 23 (PDF p. 38), after the initial reconstruction. It defines the directional derivative for every ambient v, with a continuous-linear differential. Applying its right directional limit to w and −w gives the two-sided scalar derivative used by hJ_deriv. This is not an extra Fréchet differentiability assumption. Extending J,Φ to ambient functions does not impose equations on their values away from A beyond the derivative convention explicitly stated.

The note explicitly replaces saddle existence/algorithm construction with supplied saddle point and iterates. Dropping boundedness and closedness of B and completeness does not weaken the claimed conditional convergence: these are needed in the source for existence of the supplied objects, not for the following estimate. Under plan.md section 14, the primal norm and dual inner product are the necessary structures. Independent proof: convexity and directional differentiation give the two mixed variational inequalities. Adding them and using strong monotonicity gives ⟨pₙ−p̄,Φ(uₙ)−Φ(ū)⟩≤−α‖uₙ−ū‖². The saddle dual condition makes p̄ a metric projection of p̄+ρₙΦ(ū). Metric projections onto a convex set are nonexpansive whenever those projections exist, without completeness. Expansion of the square and the Lipschitz bound give
‖pₙ₊₁−p̄‖² + β‖uₙ−ū‖² ≤ ‖pₙ−p̄‖²,
where β=ρ_min(2α−c²ρ_max)>0. Telescoping yields summability of the squared primal errors and hence convergence to the already supplied ū. No Cauchy-limit existence in V or Z is used. β depends only on α,c and the step bounds; the total error bound also depends on ‖p₀−p̄‖. The conclusion makes no stronger uniform-rate claim and no claim of dual convergence.

Vacuity: take V=Z=ℝ, A=B=ℝ, J(z)=z², J′(z)=2z, Φ(z)=z, α=2,c=1, ρₙ=ρ_min=ρ_max=1, ū=p̄=0. For any p₀, take pₙ=2^(−n)p₀ and uₙ=−pₙ/2; these really satisfy minimization and projection. This also exercises unbounded B. If c=0, Φ is constant on A and the same positive β argument works: no invalid division by c occurs. Negative c forces A to have at most one point unless Φ bound is impossible; then the conclusion is still valid. There are no junk derivatives, integrals, or missing coercivity hypotheses hidden in a zero-valued definition.

Citation/erratum follow-up: the squared norm in printed (1.9) is confirmed visually; (1.12) and the proof use the first power. The note discloses that correction. The checked paper_registry/misprints/EkelandTemam1999.md has no row for it. This is a record-maintenance omission to correct separately; no non-requested file was changed. The mathematical conclusion and the explicitly corrected source reading pass.

Verdict: PASS — the supplied-saddle-point convergence theorem matches the source argument, including the genuine uniform step bound.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concerned other notes; the aggregate notice of 388 undocumented upstream declarations was not a statement-specific warning. No nullary-Prop warning was printed for this statement. This is a fidelity audit, not a fresh compilation or kernel replay.

Known traps: no assertion here identifies the dual of L∞ with L¹, extracts weak subsequences from mere L¹ boundedness, or mistakes support on a restricted measure for compact support inside an open domain. Target-space and derivative/integral issues are addressed above.
