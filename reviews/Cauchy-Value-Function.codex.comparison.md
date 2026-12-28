# Fidelity comparison: Cauchy-Value-Function

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions from `chapter2-HJ.tex:690–738`: H is C², bounded uniformly continuous on each momentum cylinder, convex in momentum, and uniformly superlinear. L is its Legendre transform; it is continuous, convex in velocity, uniformly superlinear and bounded on bounded-velocity cylinders. Initial data u₀ is bounded uniformly continuous on real Euclidean n-space. `chapter2-HJ.tex:750–759`, Definition 2.22 and Remark 2.23: for every x and t≥0, take the infimum of ∫₀ᵗ L(γ,γ′)+u₀(γ(0)) over absolutely continuous paths with γ(t)=x. The remark identifies the intended AC class; mere existence of an integrable a.e. derivative is not equivalent to AC (the Cantor function is a counterexample). A velocity parameterization is faithful only if it recovers every AC path and uses no nonintegrable action as zero.

Verdict: PASS

The definitions match the disclosed real-valued, total extension of Definition 2.22; on the source's nonnegative-time, bounded-below data they give its genuine finite value.

## Binder and component inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `u₀ : Euc n → ℝ` | source |
| `x : Euc n` (terminal point) | source |
| `t : ℝ` (terminal time; negative-time extension is disclosed) | ruled (plan.md, section 14, concrete Euclidean calculus; proof sketch below) |
| `d : ℕ` in `Euc` and `path` (same role as n) | typing |
| `s : ℝ` in `path`, evaluation time | source |
| `ω : ℝ → Euc n` in the admissible action set | source |
| `CauchyAdmissible`: `IntervalIntegrable ω volume 0 t` | source |
| `CauchyAdmissible`: interval integrability of `L(path x t ω r,ω r)` | standing |
| `r : ℝ` in the set of action values; equality to the action | typing |
| Integration/evaluation time in `path` and `cauchyAction` | source |

## Source → note → Lean

`lean/PDEBase/Spec/Control/CauchyValue.lean:34,44,55` respectively define the two integrability conditions, the integral plus initial cost, and the infimum over these actions. `lean/PDEBase/Spec/Control/Path.lean:29,36` supplies the Euclidean abbreviation and endpoint-based primitive. In particular the path uses the oriented integral from t to r, so it ends, rather than starts, at x; the initial cost is evaluated at time zero. Values of a velocity outside the interval between 0 and t do not enter the value or its action.

The source's mistaken equivalence between integrability of an a.e. derivative and absolute continuity is resolved by its explicit next sentence choosing AC paths. The note records this reading, misprint 33 and finding `TRAN-DEF-2-22-AC`, which were checked in the registry. For the Cantor path example, an AC curve starting at y and ending at 1 costs at least `(1−y)²/2 + min(|y|,1) ≥ 1/2`, attained from y=0. The Cantor path would incorrectly lower it to zero if admitted merely by its derivative. This confirms the stated correction rather than relying on the note's assurance.

## Separate definition checks

- Bodies: PASS. `Euc` is an abbreviation, `path` is the endpoint-based primitive, `CauchyAdmissible` requires integrability of both the velocity and the cost, `cauchyAction` uses the correct orientation and initial point, and `cauchyValue` takes precisely their infimum.
- Carriers/types: PASS. Real Euclidean n-space and real actions match the source when the infimum is finite. The note explicitly discloses that the Lean definition is total for arbitrary L,u₀ and t, and returns zero for an unbounded-below action set.
- Representatives: PASS for the value and admissible action. Velocities equal a.e. on the relevant interval have identical primitives there and a.e.-equal action integrands; nothing depends on a representative of an L¹ class. Position is Euclidean here, with no quotient to choose.
- Characterization: PASS in the source setting. Every AC endpoint curve is the primitive of its a.e. derivative; every admissible primitive is AC. Under the source lower bound, a nonintegrable cost is positive-infinite action and cannot improve on the constant competitor. Dropping those paths leaves the same infimum.
- Arbitrary choice/junk: PASS with the disclosed limitations. No optimizer is chosen. The zero velocity is admissible even for arbitrary L: its path is constant x, so the integrand is the constant real L(x,0). All action integrals used in the infimum are genuine. Raw `path` and `cauchyAction` can take integral fallback values outside admissibility; they are used here only through admissible velocities. An unbounded-below infimum returns zero, and negative times are an oriented total extension, not the source's value.

The generalization needs no regularity of L for its definition or the basic nonemptiness argument. For t≥0 and lower bounds cL,m₀, all admissible actions are at least cL t+m₀, while the zero control gives a finite upper bound; thus the real infimum is genuine. This is the independent justification for the broader setting under plan.md section 14. For t<0 no PDE meaning or lower-bound theorem is asserted. At t=0 all actions equal u₀(x), so the value is exact, with no empty-infimum convention. Taking L=1,u₀=2 gives u(x,t)=t+2 for t≥0, a nonzero witness.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.
