# Fidelity comparison: Fixed-Endpoint-Value-Lower-Semicontinuous

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions: dimension n is finite; position lies in the flat unit torus, velocity in real Euclidean n-space; L is autonomous, C² jointly, and periodic in position. There exists θ>0 such that θ|w|² ≤ D²vv L(y,v)[w,w] ≤ θ⁻¹|w|² for every y,v,w. Time horizon T is positive. Integrals are Lebesgue integrals; AC paths have an almost-everywhere velocity. Infinite positive action cannot beat a finite-action competitor. `appendix-minimizers.tex:121–148`, Lemma D.4: with T and terminal point x₁ fixed, the function V(x₀), minimizing over every AC torus path from x₀ to x₁, is lower semicontinuous at every x₀. For every convergent sequence y_k→x₀ the inequality is V(x₀)≤liminf V(y_k). No extra regularity of the sequence or attained infimum is a hypothesis.

Verdict: PASS

The target proves lower semicontinuity of the disclosed fixed-lift value in every initial point. This is a legitimate restricted form of Lemma D.4; no claim that arbitrary infima of lower-semicontinuous functions are lower semicontinuous is needed.

## Binder and field inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `θ : ℝ`: a fixed uniform Hessian-bound witness | source |
| `hL : IsPeriodicTonelli L θ` | standing |
| `theta_pos : 0 < θ` (also a constructor argument) | source |
| `periodic : ∀ v, IsPeriodic (fun y => L y v)` (also a constructor argument) | standing |
| `contDiff : ContDiff ℝ 2 (Function.uncurry L)` (also a constructor argument) | source |
| `hess_lower : ∀ y v w, θ * ‖w‖² ≤ D²vv L(y,v)[w,w]` (also a constructor argument) | source |
| `hess_upper : ∀ y v w, D²vv L(y,v)[w,w] ≤ θ⁻¹ * ‖w‖²` (also a constructor argument) | source |
| `y : Euc n` in each Hessian field | source |
| `v : Euc n` in periodicity and each Hessian field | source |
| `w : Euc n` in each Hessian field | source |
| `k : Fin n → ℤ` in `IsPeriodic` | standing |
| `x : Euc n` in `IsPeriodic`; invariance under `x ↦ x + k` | standing |
| `T : ℝ` | source |
| `hT : 0 < T` | source |
| `x₁ : Euc n`, fixed terminal lift | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| `x₀ : Euc n`, all initial lifts in the function asserted lower semicontinuous | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Nested infimum index `ω : ℝ → Euc n` | source |
| Nested subtype: `Admissible 2 T 0 ω` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Nested subtype: `path x₀ 0 ω T = x₁` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Nested subtype: interval integrability of the action integrand | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |

## Source → note → Lean

`lean/PDEBase/Control/PeriodicActionMinimizers.lean:202` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean:76` have the same signature and the full `LowerSemicontinuous` conclusion, not continuity along a selected subsequence. The note explicitly states the domain ℝⁿ with x₁ fixed and links the fixed-lift value. The restriction is disclosed in its Fidelity section, as permitted by plan.md section 7; it does not establish the full torus theorem merely by identifying the two values.

The shared definitions were expanded: `Euc` is the real Euclidean space with its Euclidean norm; `path x t ω s = x + ∫ σ in t..s, ω σ`; `Admissible 2 T 0 ω` is actual measurable L² membership on `(0,T]`, not a bare norm inequality; and `lagAction` integrates L along that path. On a finite interval with T>0, L² embeds in L¹. The integral path is absolutely continuous and has velocity ω almost everywhere. Under Tonelli bounds all these action integrands are integrable, and finite-action AC competitors have L² velocities. Thus the finite-action encoding loses no source minimizers. Null-set changes of velocity do not change paths or actions; velocities are determined only almost everywhere, even though Lean represents them as functions. Periodic translations of a lift preserve its action.

## Independent proof sketch and the torus relation

For y_j→x₀, the straight-curve upper bound bounds V(y_j), while the quadratic lower bound gives a uniform lower bound. Pass first to a subsequence realizing the liminf, then choose minimizers or vanishing-error near-minimizers. Their L² velocities are uniformly bounded; with a common terminal point their positions are bounded and equi-absolutely continuous. Extract a uniformly convergent path and weakly convergent L² velocities. Convexity in velocity gives action lower semicontinuity. The limit starts at x₀ and ends at x₁, hence V(x₀)≤liminf V(y_j). The compactness is genuinely L²; an L¹-bounded sequence alone would not suffice.

The note's abbreviated assertion that torus lower semicontinuity follows using periodicity also needs coercivity, which is present. Near any fixed endpoint lift, the bound `V_lift(x₀+k) ≥ θ‖x₁−x₀−k‖²/(4T)−KT` tends to infinity uniformly as ‖k‖→∞, whereas a straight competitor provides a uniform upper bound. Only finitely many k can matter locally. The torus value is therefore locally the minimum of finitely many lower-semicontinuous lift values, and is lower semicontinuous. This supplies the missing argument; taking an arbitrary infinite infimum would not be valid.

No witness or constant occurs in the target conclusion. Constants in this proof may depend on L,θ,T,x₁ and a bounded neighborhood of x₀, and are not asserted uniform in the theorem. The kinetic example gives the continuous, nonconstant function ‖x₁−x₀‖²/(2T). Nonempty admissible sets and quadratic lower bounds rule out junk infima; every indexed action is integrable. There are no derivatives or zero denominators in the target itself. The dependency definitions have the fixed-lift and a.e. invariances described above, and choose no arbitrary optimizer.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.
