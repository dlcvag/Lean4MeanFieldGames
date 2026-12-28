# Fidelity comparison: Almost-Periodic-Function

## Source premises, reconstructed before reading note or Lean

Source: `literature/books/Tran2021/chapter-almostperiodic.tex:55–63`, Definition 5.1. Fix the Euclidean dimension n. The input is an arbitrary real-valued bounded uniformly continuous function f on R^n. For every translation vector z in R^n form x ↦ f(x+z). Almost periodic means that the entire translation family has compact closure in BUC(R^n), with its uniform norm. There is no restriction to integer shifts and no pointwise or local topology. Coercivity and the later Hamiltonian assumptions do not apply to this definition.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension in both definitions | standing |
| `f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ`, real-valued function | source |
| Continuity and boundedness carried by `f` | source |
| `z : EuclideanSpace ℝ (Fin n)`, arbitrary translation | source |
| `x`, evaluation point of the translated function | source |
| `x, y`, auxiliary points in the oscillation-bound proof | typing |
| Bound `2 * ‖f‖` and continuity proof passed to `mkOfBound` | typing |
| `UniformContinuous f` | source |
| `IsCompact (closure (Set.range (translate f)))` | source |

There is no project-defined structure hidden in the inputs. The bounded-continuous-function bundle is Mathlib's: its underlying function, continuity and bounded-range requirement are precisely the ambient C_b membership above. The topology is its norm topology, not the topology of pointwise convergence.

## Source against note; note against Lean

The source definition is at `literature/books/Tran2021/chapter-almostperiodic.tex:58–65`; the preliminary locator above includes its introduction. The note reproduces its quantifiers and the norm-compact closure condition. `lean/AnalysisBase/Spec/FunctionalAnalysis/AlmostPeriodic.lean:29` constructs exactly `x ↦ f (x + z)`, and line 45 conjoins uniform continuity with compact closure of the range over all real translation vectors.

The apparent ambient-space difference is equivalent, not a weakening. A uniform limit of uniformly continuous functions is uniformly continuous: approximate the limit within ε/3 by one function and use that function's δ for ε/3. Thus BUC is a closed subspace of C_b with the induced sup norm. Every translate of a BUC function is BUC, so its closure in C_b lies in BUC and is compact in either space exactly when compact in the other. No generalization ruling is needed for this equivalent encoding. The move to Spec is recorded in `docs/SPEC_CHANGES.md` under 11 December 2026.

## Definition-specific verdicts

- Body: PASS for both definitions; translation has the correct sign and compactness covers the full translation orbit.
- Carrier/type: PASS; bounded continuous real functions plus the uniform-continuity conjunct give exactly the source's BUC inputs. Dimension zero is a harmless one-point instance of the same definition.
- Independence of representatives: PASS; these are actual functions, not almost-everywhere classes. Bundle proof fields do not affect values.
- Characterization: PASS by the closed-subspace argument above, in both directions.
- Arbitrary choices: PASS; `mkOfBound` records a valid bound without changing any value. The factor 2 is only an oscillation estimate, not a multiplier on f. No chosen subsequence, representative or fallback value occurs.

Constants have singleton translation orbits, so the predicate is satisfiable. In dimension one, arctan is bounded uniformly continuous but its integer translates converge pointwise to π/2 while staying sup-distance π from that constant; no subsequence converges uniformly. Hence the predicate is not automatic. There is no derivative, integral or division to trigger a junk value. The norm is genuine on bounded functions. No support, L-infinity-duality, vector-target or weak-L1-compactness trap is used. This is the complete source definition, not a weak substitute for a theorem. Quantifiers are readable; there are no theorem constants or conclusion witnesses with undisclosed dependencies.

Verdict: PASS
The two declarations and the note characterize Definition 5.1 exactly, with an equivalent ambient-space encoding.

## Mechanical checks and scope

Ran `mfg.py coherence` without writes. It emitted no mechanical warning for these declarations (in particular, no argument-free Prop in their closure). It returned failure only because `docs/ledger.csv` is stale, and reported 459 upstream declarations lacking notes globally; neither is evidence of a fidelity failure here. No ledger was regenerated. This is a source/text fidelity audit, not a new compilation or kernel replay. There is no challenge assigned to this definition audit. No other system's comparison was read.

The citation key `tranHamiltonJacobiEquationsTheory2021` matches the canonical bibliography entry for Hung Vinh Tran, AMS GSM 213 (2021). The author's LaTeX in `literature/books/Tran2021/` was read from the main checkout's literature directory because this worktree has no literature directory. The recorded misprints in `paper_registry/misprints/Tran2021.md` do not alter these definitions. Source locations below are repository-relative.

Validation: `mfg.py audit-form` accepted this comparison, including its verdict and binder table. Only the four requested comparison files were written; no audit record, approval or git write was made.
