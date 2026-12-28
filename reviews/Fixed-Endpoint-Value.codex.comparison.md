# Fidelity comparison: Fixed-Endpoint-Value

## Source premises reconstructed first

Source inspected: `literature/books/Tran2021/` in the main checkout (the audit worktree has no literature directory). The following reconstruction was written before opening the target Lean or challenges.

Standing assumptions: dimension n is finite; position lies in the flat unit torus, velocity in real Euclidean n-space; L is autonomous, C² jointly, and periodic in position. There exists θ>0 such that θ|w|² ≤ D²vv L(y,v)[w,w] ≤ θ⁻¹|w|² for every y,v,w. Time horizon T is positive. Integrals are Lebesgue integrals; AC paths have an almost-everywhere velocity. Infinite positive action cannot beat a finite-action competitor. `appendix-minimizers.tex:39,59–79`, Lemma D.2 defines V for fixed terminal point x₁ and T>0, with variable initial torus point x₀, as the infimum of action over all AC paths with those endpoints. Straight segments give a finite upper bound, and uniform coercivity gives a finite lower bound. Fixed lifts would instead define a single winding class; that distinction must be disclosed.

Verdict: PASS

The definition is the explicitly disclosed value with both Euclidean endpoint lifts fixed. It is not identified with the unrestricted torus value, and the finite-action guard prevents the nonintegrable-integral fallback.

## Binder and component inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (or `d`): dimension of `Euc = EuclideanSpace ℝ (Fin n)` | standing |
| `L : Euc n → Euc n → ℝ`: autonomous Lagrangian | source |
| `T : ℝ`, interpreted in the note for T>0 | source |
| `x₀ : Euc n`, fixed initial lift | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| `x₁ : Euc n`, fixed terminal lift | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| `ω : ℝ → Euc n`, index of the infimum | source |
| Subtype component `Admissible 2 T 0 ω` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Subtype component `path x₀ 0 ω T = x₁` | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Subtype component: interval integrability of the action integrand | ruled (docs/SPEC_CHANGES.md, 12 December 2026) |
| Integration time s in lagAction and path | source |

## Source → note → Lean

`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:74` takes an indexed real infimum over exactly the three conditions displayed in the note: L² velocity, endpoint equality in Euclidean space, and integrable cost. T>0 is a condition of the mathematical interpretation in the note, not a binder of the total Lean definition; the Behaviour section states that T≤0 has no intended meaning. `docs/SPEC_CHANGES.md`, 12 December 2026, records both the integrability change and retention of fixed real endpoints.

The source's torus V minimizes over all winding classes. The note explicitly gives the relation `V_torus([x₀]) = inf_k V_lift(x₀+k)` with x₁ fixed, equivalent by periodic translation to minimizing over terminal lifts x₁+k with x₀ fixed. Its kinetic example correctly distinguishes 1/2 from 0 at n=T=1, x₀=0,x₁=1. The phrase in Why it matters identifying it as the function of Lemma D.2 must be read with this explicit restriction in the Statement and Fidelity; the audit does not count this definition alone as the full torus result.

The shared definitions were expanded: `Euc` is the real Euclidean space with its Euclidean norm; `path x t ω s = x + ∫ σ in t..s, ω σ`; `Admissible 2 T 0 ω` is actual measurable L² membership on `(0,T]`, not a bare norm inequality; and `lagAction` integrates L along that path. On a finite interval with T>0, L² embeds in L¹. The integral path is absolutely continuous and has velocity ω almost everywhere. Under Tonelli bounds all these action integrands are integrable, and finite-action AC competitors have L² velocities. Thus the finite-action encoding loses no source minimizers. Null-set changes of velocity do not change paths or actions; velocities are determined only almost everywhere, even though Lean represents them as functions. Periodic translations of a lift preserve its action.

## Separate definition checks

- Body: PASS. The infimum contains precisely the finite-action admissible controls with the required real endpoint.
- Carrier/type: PASS for the disclosed fixed-lift, real-valued definition. In the Tonelli setting, the straight velocity `(x₁−x₀)/T` makes the set nonempty and the uniform lower bound makes its infimum finite. Outside that setting the Behaviour section discloses the empty/unbounded infimum fallback.
- Representatives: PASS for its stated carrier. A.e. changes of velocity do not matter. Simultaneously translating both endpoints by a lattice vector preserves the value for periodic L. Changing just one lift generally changes the value, as the note correctly illustrates; this is not a well-defined torus function by itself.
- Characterization: PASS as the fixed-homotopy finite-action problem, with the torus distinction disclosed. Under Tonelli hypotheses the AC and L² finite-action infima agree by quadratic growth and finite straight competitors.
- Arbitrary choice/junk: PASS within the source assumptions and with the stated extension caveat. No particular minimizer or lift is selected by `Classical.choose`; x₀,x₁ are explicit parameters. Every included cost is integrable, and T>0 legitimizes the straight competitor's division.

For the kinetic Lagrangian the value is exactly ‖x₁−x₀‖²/(2T), by Cauchy–Schwarz and the straight curve. For L(v)=v⁴+1, T=1 and identical endpoints it is 1, attained by zero velocity: the previously possible infinite-action zero is excluded. These are nonvacuous checks of both the body and its intended meaning. Misprint 20 in the registry concerns the isolated statement's use of x₁; the source does introduce it as standing data at line 39, which was checked.

## Mechanical checks and scope

The compiled export was checked current before running read-only `mfg.py coherence`. It printed no argument-free `Prop` warning for any target; the target closures were also inspected directly with `coherence.disguised_theorems`, returning no warnings. Coherence did report this note's generated book page out of sync and the ledger out of date, plus a project-wide count of 489 missing upstream notes. These are recorded here as generation/coverage issues, not mathematical evidence. No generated file was changed. No fresh compilation or kernel replay is claimed. Only this requested comparison was written for this note; no other auditor's comparison was opened.

The bibliography key resolves to Hung Vinh Tran, *Hamilton–Jacobi Equations: Theory and Applications*, AMS GSM 213 (2021), in `bibliography/mfgv10_nn.bib:16365`. Source passages were checked in the local TeX, not inferred from the note. Compact-support density, L∞ duality and abstract-target-space traps do not enter these statements. Euclidean target spaces are finite dimensional; where compactness is used it is based on the quadratic L² bound, not weak compactness of a merely bounded L¹ sequence.
