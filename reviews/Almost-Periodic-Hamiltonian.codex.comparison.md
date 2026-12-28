# Fidelity comparison: Almost-Periodic-Hamiltonian

## Source premises, reconstructed before reading note or Lean

Source: `literature/books/Tran2021/chapter-almostperiodic.tex:95–103`, Definition 5.3. Fix n and a continuous real Hamiltonian H on R^n × R^n. For every real R>0, all translates (y,p) ↦ H(y+z,p), with arbitrary z in R^n, restricted to R^n × closedBall(0,R), must form a relatively compact family in BUC of that slab, with the uniform norm jointly in both variables. Boundedness and uniform continuity on each slab are part of membership in that ambient space. The coercivity imposed subsequently for the chapter is a separate assumption, not part of this predicate.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, in both definitions | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `R : ℝ`, universally quantified slab radius | source |
| `0 < R` in `IsAlmostPeriodicInSpace` | source |
| `R` implicit in the auxiliary `translateInSpace` | typing |
| `h : (ℝⁿ × closedBall 0 R) →ᵇ ℝ` | typing |
| Continuity and boundedness carried by `h` | source |
| `y : ℝⁿ` and `p : closedBall 0 R` in the agreement clause | source |
| Ball membership proof carried by subtype `p` | source |
| `h (y,p) = H y p.1` | typing |
| `UniformContinuous h` | source |
| `IsCompact (closure (Set.range (translateInSpace h)))` | source |
| `z : ℝⁿ`, arbitrary space translation | source |
| `q : ℝⁿ × closedBall 0 R`, translated evaluation point | source |
| `q₁, q₂`, auxiliary points in the bound proof | typing |
| Continuity proof and oscillation bound `2 * ‖h‖` | typing |

The existential bundle h packages the uniquely determined restriction, not a selectable Hamiltonian. There is no project-defined structure in these inputs; the bounded-continuous-function bundle is Mathlib's.

## Source against note; note against Lean

`literature/books/Tran2021/chapter-almostperiodic.tex:95–103` requires joint uniform-norm relative compactness on every closed momentum slab. The note preserves this and `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:50` has exactly `∀ R, 0 < R → ∃ h, agreement ∧ UniformContinuous h ∧ compact closure`. Line 29 translates only q.1 and preserves q.2, including its closed-ball membership. There is no interchange of `∀ R` and translation quantifiers, no restriction to a single R, and no merely pointwise-in-p compactness.

The source starts with continuous H; Lean's predicate implies this rather than assuming it. At any (y₀,p₀), choose R>‖p₀‖. On the open neighbourhood ℝⁿ × B(0,R), H agrees with the continuous h supplied by that R. This proves global continuity locally at every point. Conversely the source condition supplies exactly such a bounded continuous restriction and its agreement equation. Every translate of h is uniformly continuous, and BUC is closed in C_b: use the uniform-limit ε/3 argument. Consequently their orbit closures and compactness agree. The product maximum metric gives the usual product uniform structure. These are equivalent encodings, not unsupported generalizations. The Spec move is documented in `docs/SPEC_CHANGES.md` under 11 December 2026.

## Definition-specific verdicts

- Body: PASS for translation and predicate; the correct variable is translated and the momentum ball is closed.
- Carrier/type: PASS; existential C_b membership plus uniform continuity is exactly BUC membership on every positive-radius slab. Missing explicit global continuity is recovered as above.
- Independence of representatives: PASS; agreement determines h at every point and proof irrelevance removes dependence on subtype membership proofs.
- Characterization: PASS, in both directions by the continuity and closed-subspace arguments.
- Arbitrary choices: PASS; h is existential but pointwise unique. No `Classical.choose`, changed values or zero fallback is involved; `2 * ‖h‖` is only a construction bound.

H(y,p)=‖p‖ witnesses satisfiability: on a fixed slab it is bounded uniformly continuous and its space orbit is a singleton. In dimension one, H(y,p)=‖p‖-arctan(y) fails: restricting any putatively uniformly converging translation subsequence to p=0 gives the impossible uniform convergence of the arctan translates. There is no vacuity from an empty slab since R>0. The helper translation is meaningful even for an empty slab but the predicate never uses one. No derivatives, integrals or junk suprema occur. Coercivity is correctly absent from this definition and remains a separate chapter assumption. There is no weak theorem replacement or any of the listed support, duality, vector-target or L1 compactness traps. h may depend on H and R, as the source's restriction does; there are no theorem constants to audit.

Verdict: PASS
The note and Lean faithfully encode Definition 5.3, including joint uniform control and the source's continuity requirement.

## Mechanical checks and scope

Ran `mfg.py coherence` without writes. It emitted no mechanical warning for these declarations (in particular, no argument-free Prop in their closure). It returned failure only because `docs/ledger.csv` is stale, and reported 459 upstream declarations lacking notes globally; neither is evidence of a fidelity failure here. No ledger was regenerated. This is a source/text fidelity audit, not a new compilation or kernel replay. There is no challenge assigned to this definition audit. No other system's comparison was read.

The citation key `tranHamiltonJacobiEquationsTheory2021` matches the canonical bibliography entry for Hung Vinh Tran, AMS GSM 213 (2021). The author's LaTeX in `literature/books/Tran2021/` was read from the main checkout's literature directory because this worktree has no literature directory. The recorded misprints in `paper_registry/misprints/Tran2021.md` do not alter these definitions. Source locations below are repository-relative.

Validation: `mfg.py audit-form` accepted this comparison, including its verdict and binder table. Only the four requested comparison files were written; no audit record, approval or git write was made.
