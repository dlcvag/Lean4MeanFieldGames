# Fidelity comparison: Cauchy-Value-DPP

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions from `chapter2-HJ.tex:690–738`: H is C², bounded uniformly continuous on each momentum cylinder, convex in momentum, and uniformly superlinear. L is its Legendre transform; it is continuous, convex in velocity, uniformly superlinear and bounded on bounded-velocity cylinders. Initial data u₀ is bounded uniformly continuous on real Euclidean n-space. `chapter2-HJ.tex:764–814`, Theorem 2.24: for every x, t>0 and 0≤s≤t, u(x,t) equals the infimum of the action from s to t plus u(γ(s),s), over AC paths ending at x at t. The cut s=0 and s=t are included. The initial condition u(x,0)=u₀(x) follows from Definition 2.22. There is no existential constant or selected optimal control in this assertion.

Verdict: PASS

The two target statements preserve every cut time of Theorem 2.24 and the initial condition. The weaker lower-bound assumptions are sufficient by an independent concatenation argument.

## Binder and component inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `u₀ : Euc n → ℝ` | source |
| `cL : ℝ`, a global lower bound for L | standing |
| `m₀ : ℝ`, a global lower bound for u₀ | standing |
| `hL_lb : ∀ z v, cL ≤ L z v` | standing |
| `z : Euc n` in the lower-bound hypotheses | source |
| `v : Euc n` in hL_lb | source |
| `hu₀_lb : ∀ z, m₀ ≤ u₀ z` | standing |
| `x : Euc n`, every terminal point | source |
| `s : ℝ`, cut time | source |
| `t : ℝ`, horizon (zero also allowed) | ruled (plan.md, section 14, concrete Euclidean calculus; proof sketch below) |
| `hs : 0 ≤ s` | source |
| `hst : s ≤ t` | source |
| `ω : ℝ → Euc n` in the admissible action set | source |
| `CauchyAdmissible`: `IntervalIntegrable ω volume 0 t` | source |
| `CauchyAdmissible`: interval integrability of `L(path x t ω r,ω r)` | standing |
| `r : ℝ` in the set of action values; equality to the action | typing |
| Integration/evaluation time in `path` and `cauchyAction` | source |

## Source → note → Lean

The signatures in `lean/PDEBase/Control/CauchyValue.lean:99,279` agree with `Challenges/PDEBase/Control/CauchyValue.lean:26,37` and the two parts of the note. The right-hand action integral is from s to t, the intermediate value is at time s and at the position `path x t ω s`, and the infimum's controls are admissible over the whole [0,t]. Restricting a full admissible control gives a finite-cost terminal segment; conversely a finite-cost terminal segment can be extended back to zero by the constant path at its initial point. Thus this indexing agrees with the source's segment formulation, not a smaller unrelated control problem.

The lower bounds are consequences of the source data: `L(x,v) ≥ −H(x,0)` follows directly by taking p=0 in the Legendre supremum, and H(x,0) is uniformly bounded; u₀ is bounded. The source's C², convexity and superlinearity assumptions are not silently added to the Lean theorem. They are unnecessary for this algebraic identity. There are no conclusion constants or selected optimal paths.

## Independent proof sketch for the general statement

The zero control supplies nonempty action sets even without measurability or continuity assumptions on arbitrary L: it evaluates L at a single constant pair. The left-hand costs are bounded below by cL t+m₀. Intermediate values are at least cL s+m₀, so all right-hand costs are also at least cL t+m₀. Thus both real infima are genuine.

Restriction splits the action of any full control and bounds its first portion below by the intermediate value, proving one inequality. For the reverse inequality, fix a right-hand control and concatenate its last segment with an ε-optimal first segment for the intermediate value. Interval integrability is preserved under restriction and concatenation, the generated paths agree on their segments, and the costs add. Let ε decrease to zero and take the outer infimum. This proof establishes the broader concrete Euclidean statement allowed by plan.md section 14, without assuming existence of minimizers. At s=0 it reduces to the definition; at s=t it is an infimum of the same intermediate value; at t=0 the action set is the singleton {u₀(x)}. No endpoint is omitted.

The nested definitions have their literal integral and infimum meanings under the above bounds; there is no chosen optimizer or hidden theorem bundle. L=1,u₀=2 gives u(x,t)=t+2 and both sides agree nontrivially. No zero derivative, nonintegrable integral or division-by-zero fallback proves this result. It is the complete DPP, not merely one inequality or the zero-time case.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.
