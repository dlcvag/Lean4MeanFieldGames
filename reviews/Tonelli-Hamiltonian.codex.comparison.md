# Fidelity comparison: Tonelli-Hamiltonian

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:17–24, 619–638`.

H is a C² real Hamiltonian on T^n×R^n. There exists θ>0, chosen once for H, such that θ|w|² ≤ D²_pp H(y,p)[w,w] ≤ θ⁻¹|w|² for every y,p,w. Torus means unit lattice periodicity. This is the particular uniformly quadratic Tonelli condition in this book, not merely strict convexity and superlinearity. Continuity, convexity and uniform coercivity are standing and also follow from this condition in positive finite dimension.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : finite Euclidean dimension | source |
| H : real Hamiltonian | source |
| θ : real constant | source |
| theta_pos : 0 < θ | source |
| contDiff : joint C² regularity | source |
| hessian_lower : lower quadratic bound for every y,p,w | source |
| hessian_upper : upper quadratic bound for every y,p,w | source |

## Comparison and checks

Current structure and constructor: `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean:38`. The constructor `IsTonelliHamiltonian.mk` takes exactly the four displayed fields after its parameters; it adds no concealed premise. Definition body: PASS. The second derivative is `fderiv ℝ (fderiv ℝ (H y)) p w w`, the bilinear Hessian evaluated twice on w. C² guarantees its existence and symmetry. Both lower and upper bounds have the printed common constant θ and reciprocal θ⁻¹.

Carrier/type: PASS. Periodicity is explicitly separated into hH by the note, so this predicate names the C² uniform-Hessian part of the source's torus hypothesis. With periodicity, lifts and torus formulation agree. Representative independence: PASS for pointwise smooth lifts; it is not a predicate on a.e. classes. Characterization: PASS for the stated quadratic Tonelli condition, not the broader conventional definition using only strict convexity and superlinearity. Arbitrary choice: PASS. θ is supplied, no choice operator selects it, and θ>0 prevents reciprocal-zero junk.

Nonvacuity: H=norm(p)²/2−V(y) with V C² and θ=1. In positive dimension norm(p)^4 fails the positive lower bound at p=0. In dimension zero, the Hessian inequalities are empty and the predicate correctly reduces to positive θ and smoothness; the note's examples of failure and degree-two necessity should be understood in its positive-dimensional PDE setting. Taylor integration gives the stated quadratic growth with an absorbable linear term when periodicity bounds H(y,0) and DpH(y,0). The note correctly avoids absorbing that term with zero slack: q²/2+q disproves that stronger claim. There is no hidden unproved proposition in the structure.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
