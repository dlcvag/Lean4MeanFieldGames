# Fidelity comparison: Global-Characteristic

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/appendix-2d-rate.tex:19–56, 124–139`.

The appendix works in dimension two under the homogeneous convex periodic setting of the two-dimensional theorem. Fix p on the effective unit level and a periodic Lipschitz corrector v. The lifted projected Mather orbit ξ is defined on all R; v is differentiable along it and ξ′=D_pH(ξ,p+Dv). It calibrates every finite segment. The general-p lemma concerns a global characteristic for arbitrary p₀ when k>1. The source does not define a global curve by an ODE with an unguarded derivative at nondifferentiability points. Normalizing ξ(0) into the unit cell is a choice of lift, not an intrinsic restriction.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : finite Euclidean dimension | source |
| H : Hamiltonian | source |
| p : momentum | source |
| v : function | source |
| ξ : curve | source |
| ContDiff ℝ 1 ξ | source |
| Continuous (t ↦ gradient v (ξ t)) | source |
| Every t : ℝ | source |
| DifferentiableAt ℝ v (ξ t) | source |
| DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t)) | source |
| deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t)) | source |

## Comparison and checks

Current body: `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean:84`. Definition body: PASS. The velocity has the positive Hamiltonian-gradient sign in `global-chara`; there is no missing minus sign from the backward-time convention. Carrier/type: PASS. R-valued time is the global orbit parameter. The dimensional formulation names the same local differential relation as Appendix G; it does not generalize the two-dimensional Hedlund theorem.

Representative independence: PASS. These are pointwise functions, not a.e. representatives or quotient orbits. Periodic lifts of a source corrector have the same local gradients under integer translation. Characterization: PASS. C¹ along the curve is implemented as differentiability at each visited point plus continuous gradient trace, not the insufficient assertion that v∘ξ alone is C¹. When v is a cell solution and H is differentiable at its tested momenta, the viscosity equation holds classically at those points. Chain rule and Fenchel equality then give calibration of every finite interval. Thus the ODE recovers the source meaning, rather than accepting arbitrary curves merely consistent with it. The definition deliberately leaves the cell equation to its users and does not claim every global orbit belongs to a specified Mather set.

Arbitrary-choice/junk verdict: PASS. Both gradients have differentiability guards, and ξ is C¹ everywhere. H(y,q)=norm(q), p=0, v=0, ξ=0 in positive dimension is rejected because H is not differentiable at zero. H=norm(q)²/2, v=0, ξ=x+tp is a genuine witness; a constant ξ fails for nonzero p. The extra guard and continuous-gradient trace are recorded in `docs/SPEC_CHANGES.md`, 13 December 2026. No integrals or divisions are used here.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
