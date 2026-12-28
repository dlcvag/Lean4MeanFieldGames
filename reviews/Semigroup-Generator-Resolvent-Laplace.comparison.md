# Fidelity comparison: Semigroup-Generator-Resolvent-Laplace

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Evans, literature/books/foundations/Evans2010.pdf, §7.4.1, pp. 434–438, Theorem 3(ii), (14): fix a real Banach space X and a strongly continuous contraction semigroup S on X. For every real λ>0, λI−A:D(A)→X is bijective. Its bounded inverse Rλ obeys ‖Rλ‖≤1/λ and, for every u∈X, Rλu=∫₀∞exp(−λt)S(t)u dt. Integrability follows from the contraction bound; the inverse and its bound depend only on S,λ and λ, respectively. No compactness, finite dimension or uniform operator-norm continuity is assumed.

Verdict: PASS — The positive-parameter resolvent, integrability, representation, and uniform norm bound match Evans.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| X : Type* | typing | Ambient carrier |
| [NormedAddCommGroup X] | standing | Real Banach-space additive norm |
| [NormedSpace ℝ X] | standing | Real scalar convention |
| [CompleteSpace X] | standing | Banach assumption |
| S : ℝ → X →L[ℝ] X | source | Bounded-linear semigroup family; negative times unused |
| hS : IsContractionSemigroup S | source | Evans §7.4.1 standing contraction assumption |
| hS.map_zero | source | S(0)=I, (4) |
| hS.map_add | source | ∀ t,s≥0, S(t+s)=S(t)S(s), (5) |
| hS.strong_continuous | source | ∀ u, orbit continuous on [0,∞), (6) |
| hS.norm_le_one | source | ∀ t≥0, operator norm ≤1, (7) |
| l : ℝ | source | Resolvent parameter |
| hl : 0 < l | source | Theorem 3(ii) |
| u : X in integrability conclusion | source | Every vector |
| u : X in representation conclusion | source | Every vector |

## Source → note → Lean

Read `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean:420` and the semigroup specification. The four conclusion conjuncts exactly match the four numbered clauses of the note. The source's [0,∞) integral is represented over (0,∞), whose omitted endpoint has Lebesgue measure zero. Strong continuity is orbit continuity, not the stronger operator-norm continuity. No finite-dimensional or separability hypothesis was smuggled in. No challenge is specified.

`unboundedResolventSet` means bijectivity of λI−A on A's actual domain; it does not silently replace an unbounded operator by a bounded one. `unboundedResolvent` at line 258 returns 0 unless A is closed and λ belongs to that set. That fallback is unreachable here: a C₀ contraction generator is closed, and the first conjunct proves membership. Closedness follows independently by passing to the limit in S(t)u_n−u_n=∫₀ᵗS(s)Au_n ds when u_n→u and Au_n→v, then dividing by t and letting t↓0. The algebraic inverse is unique, so its classical construction is choice-independent.

Independent verification: dominate ‖exp(−λt)S(t)u‖ by exp(−λt)‖u‖. Its integral is ‖u‖/λ, giving genuine Bochner integrability and the operator norm bound. Shifting the Laplace integral proves (λI−A)Rλu=u; applying the orbit derivative identity to u∈D(A) gives Rλ(λI−A)u=u. Thus the formula is an inverse, not just a right inverse. R depends on S and λ; the numerical bound depends only on λ, exactly as Evans states.

Vacuity check: S(t)=I on ℝ yields A=0 and Rλ=(1/λ)I. λ>0 protects the reciprocal and integrability at infinity. All project bundle fields are inventoried above; the semigroup generator's domain/linear-map structure has its literal limit meaning. The result covers the full cited assertion. The familiar compact-support, L∞ duality, and weak-L¹-compactness traps are inapplicable.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
