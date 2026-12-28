# Fidelity comparison: Action-Minimizer

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions: dimension n is finite; position lies in the flat unit torus, velocity in real Euclidean n-space; L is autonomous, C² jointly, and periodic in position. There exists θ>0 such that θ|w|² ≤ D²vv L(y,v)[w,w] ≤ θ⁻¹|w|² for every y,v,w. Time horizon T is positive. Integrals are Lebesgue integrals; AC paths have an almost-everywhere velocity. Infinite positive action cannot beat a finite-action competitor. `chapter-weakkam.tex:102–109`, Definition 7.1: for each AC ξ on [0,T], minimality means A_T[ξ]≤A_T[γ] for every AC γ having the same two torus endpoints. All winding classes are compared; no single homotopy class is fixed.

Verdict: PASS

The defining comparison now includes all winding classes and excludes nonintegrable actions. The note states its exact L² finite-action definition and explains when it agrees with the source's AC-path definition.

## Binder and component inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `T : ℝ`, with positivity inside the predicate | source |
| `x₀ : Euc n`, chosen lift of the initial torus point | standing |
| `ω : ℝ → Euc n`, velocity of the proposed minimizer | source |
| `IsActionMinimizer` component `0 < T` | source |
| Component `Admissible 2 T 0 ω`, i.e. `MemLp ω 2 (volume.restrict (Ioc 0 T))` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Component: interval integrability of `L(path x₀ 0 ω s,ω s)` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Competitor `ω′ : ℝ → Euc n`, universally quantified | source |
| Competitor hypothesis `Admissible 2 T 0 ω′` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Competitor hypothesis: interval integrability of its action integrand | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Competitor endpoint hypothesis `∃ k, path x₀ 0 ω′ T = path x₀ 0 ω T + k` | source |
| `k : Fin n → ℤ` witnessing equality of torus endpoints | standing |
| Comparison component `lagAction L T x₀ ω ≤ lagAction L T x₀ ω′` | source |

## Source → note → Lean

The formula in the Statement matches `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:94`, including the candidate's integrability, the competitor's integrability and the existential lattice displacement. The torus endpoints are equal, not necessarily their real lifts. The fixed initial lift does not restrict the source class: each AC torus curve from that point has a unique lift beginning at x₀. The equation `γ′(T)=γ(T)+k` has the correct sign because k ranges over the whole lattice.

The shared definitions were expanded: `Euc` is the real Euclidean space with its Euclidean norm; `path x t ω s = x + ∫ σ in t..s, ω σ`; `Admissible 2 T 0 ω` is actual measurable L² membership on `(0,T]`, not a bare norm inequality; and `lagAction` integrates L along that path. On a finite interval with T>0, L² embeds in L¹. The integral path is absolutely continuous and has velocity ω almost everywhere. Under Tonelli bounds all these action integrands are integrable, and finite-action AC competitors have L² velocities. Thus the finite-action encoding loses no source minimizers. Null-set changes of velocity do not change paths or actions; velocities are determined only almost everywhere, even though Lean represents them as functions. Periodic translations of a lift preserve its action.

## Separate definition checks

- Body: PASS. The positive horizon, candidate admissibility and universal minimality comparison match the Statement.
- Carrier/type: PASS. Raw real-valued velocities encode AC Euclidean lifts; the source interpretation is asserted only in the periodic Tonelli setting, as the Fidelity section says. The definition remains a precise restricted finite-action predicate for arbitrary L.
- Representatives: PASS. A.e. velocity changes preserve admissibility and action. With periodic L, changing x₀ by an integer vector preserves the predicate. The note correctly does not assert torus representative independence for nonperiodic L.
- Characterization: PASS under the source standing assumptions. Quadratic coercivity makes finite action equivalent to the admissible L² class; a straight curve has finite action, so an infinite-action curve can neither minimize nor defeat a finite-action minimizer.
- Arbitrary choice/junk: PASS. No chosen optimizer or real infimum enters the predicate; both compared integrals are explicitly integrable. T≤0 is excluded inside the definition.

For L(v)=v²/2, T=1 and x₀=0, ω=0 is a minimizer and ω=1 is not: the latter costs 1/2 and competes with the zero path to the same torus point. More generally constant velocities minimize precisely when their displacement is a shortest lattice representative, by Jensen's inequality. The note's descriptions of “constant velocities” and “nonconstant” are understood in its stated L² setting, hence almost everywhere: changing one value of a constant velocity leaves a minimizer. This does not change the Statement or definition, but that a.e. qualification would make the Behaviour paragraph more precise. There is no weak theorem target or hidden minimizer-existence assertion.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.
