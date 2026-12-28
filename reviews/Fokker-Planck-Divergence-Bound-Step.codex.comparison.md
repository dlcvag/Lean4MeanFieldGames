# Fidelity comparison: Fokker-Planck-Divergence-Bound-Step

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

The proof of Theorem 4.11, pp. 39–40, fixes d>2, β_n≥0, β_{n+1}=2(β_n+1)/d and q_n=d(β_{n+1}+1)/(d−2). Assuming an induction bound on the β_n+1 moment at every time and the weighted divergence-square integral bound, it combines (4.14)–(4.17) with Proposition 4.10. The next moment is bounded by constants times its initial moment, the divergence bound, and a time-dependent constant. Constants are uniform in the solution once these data are fixed.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The note discloses precisely the restricted induction step: it assumes the
Sobolev consequence used by the source and retains only the new moment bound,
not the extra time-integrated high norm. It does not purport to prove
Proposition 4.10. Its Statement names every bound and the conditional Sobolev
hypothesis; its Fidelity section explains what was omitted. These limitations
fall under plan.md section 7. The existence of M_next precedes m and b in Lean,
so M_next can depend on d,T,βn,βnext,M_n,C_div,M₀,C_S only; βnext is fixed by
βn and d. It cannot be chosen after seeing the solution.

Independent proof also justifies the lower regularity and removal of the upper
restriction on βn under plan.md section 14. Set B=βnext>0 and
K=M_n^(2/d) C_S>0. Hölder gives ∫m^(2B+1)≤K(G+1),
where G=∫|D(m^((B+1)/2))|². Weighted Young gives
B times the absolute divergence term ≤ B D/(4δ)+Bδ K(G+1),
where D=∫|div b|²m. Choose δ=2/((B+1)K). Integrating the power identity
absorbs half of 4B G/(B+1) and yields a bound
M₀+B C_div/(4δ)+Bδ K T. A strictly larger positive number is a valid M_next.
This argument uses precisely the hypotheses in the target.

Joint C1 regularity implies continuity of the divergence and of the first
spatial derivatives on the closed space-time cell; positivity makes all powers
smooth there. Thus both the divergence-square integral and the gradient
energies are integrable, not zero fallbacks. T>0 gives genuine endpoint
within-derivatives. All hypotheses are simultaneously satisfiable with m=1,
b=0, M_n=M₀=C_S=1, C_div=1. The universal theorem may be vacuous for some
incompatible small bounds, which is normal and does not make it vacuous as a
statement. The assumptions do not include the requested next-moment bound.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Divergence-Bound-Step.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/DivergenceBound.lean:438` and `Challenges/PDEBase/FokkerPlanck/DivergenceBound.lean:79`: `fokker_planck_divergence_bound_step`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_divergence_bound_step` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `βn : ℝ` | source |
| `βnext : ℝ` | source |
| `M_n : ℝ` | source |
| `C_div : ℝ` | source |
| `M₀ : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `C_S : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hd : 2 < (d : ℝ)` | source |
| `hT : 0 < T` | standing |
| `hβn : 0 ≤ βn` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hβnext : βnext = (2 / (d : ℝ)) * (βn + 1)` | source |
| `hMn : 0 < M_n` | source |
| `hCdiv : 0 < C_div` | source |
| `hM₀ : 0 < M₀` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hCS : 0 < C_S` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| M_next : R, existential and positive, before m,b | source |
| m : R^d × R → R, universally quantified after the output constant | source |
| b : R^d × R → R^d, universally quantified after the output constant | source |
| joint C1 regularity of m on R^d × [0,T] | ruled (plan.md section 14; generalization independently proved in this comparison) |
| C2 regularity of each spatial slice of m | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of m at every time | standing |
| strict positivity of m at every x and every time | standing |
| joint C1 regularity of b on R^d × [0,T] | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of b at every time | standing |
| classical PDE at every x and t∈[0,T] | source |
| lower moment bound at every time, ≤ M_n | source |
| initial next moment bound, ≤ M₀ | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| weighted divergence square space-time bound, ≤ C_div | source |
| Sobolev bound at every time, with the fixed C_S | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| conclusion: every t∈[0,T] | source |
| local spatial binder x (including hypotheses, conclusions and integrals) | standing |
| local spatial dummy y in any derivative, where present | typing |
| local spatial dummy z in iterated derivatives, where present | typing |
| coordinate summation binder i : Fin d | typing |
| local time binder t (each occurrence) | standing |
| membership hypothesis t∈[0,T] (each occurrence) | source |
| local time dummy s in derivatives or integrals | typing |
| IsPeriodic integer-vector binder k : Fin d → Z | standing |
| IsPeriodic base-point binder x | standing |
| euclideanCell coordinate binder i and conditions 0<x_i≤1 | standing |

Definition checks (dependencies, not separate definition targets):
`AnalysisBase.Domains.euclideanCell` is exactly {x : R^d : 0<x_i≤1 for all i}
(`lean/AnalysisBase/Spec/Domains/Torus.lean:43`), with ordinary Euclidean volume.
Its body and carrier pass; its volume is one, including the empty product when d=0.
It is a concrete set with no representative choice or fallback. Where periodicity
occurs, `IsPeriodic` means invariance under every integer vector, not compact
support (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). Its body, type,
characterization and independence of representatives pass. It has no fields
beyond its displayed universal condition and no arbitrary choice.

`partialDeriv i f x` is `fderiv ℝ f x (EuclideanSpace.single i 1)`
(`lean/AnalysisBase/Spec/Domains/Torus.lean:31`). Its body and Euclidean carrier
pass and its characterization as the ordinary coordinate derivative holds here
because the relevant slices are differentiable. Mathlib's Euclidean gradient is
the same derivative under the Riesz identification. These functions have a zero
fallback outside differentiability; the hypotheses here exclude that fallback.
`derivWithin` uses [0,T], on which within-derivatives are unique, including at either endpoint,
when T>0; it does not assert any derivative of an arbitrary exterior extension.
There is no quotient-representative or arbitrary-witness dependency in these
operators on this regularity class.

No additional project structure or bundle occurs in these signatures. The periodicity predicate, when used, is fully expanded above; a reference to the note Smooth-Periodic-Function does not insert a SmoothPeriodic structure binder into these theorems.

Mechanical warnings: `mfg.py coherence` was run without `--write`. It reported
no warning for this statement or its local definition closure, including no
argument-free Prop assumption. Its only two failures were stale built book and
status editions; it also reported the project-wide upstream-note inventory.
These do not certify mathematical fidelity and were not repaired in this audit.

Readability and known traps: real scalar functions and finite-dimensional
Euclidean vectors have their standard meanings. There is no claim about the
dual of L-infinity, weak sequential compactness from an L1 bound, or compact
support relative to a restricted measure. There is no unspecified vector-valued
Banach-space hypothesis. Any weak-target limitation is discussed explicitly
above. This is a statement audit, not a new kernel replay or build.

Validation: checked with `mfg.py audit-form`. No audit/approval/review record was
made, and no other system's comparison was read.
