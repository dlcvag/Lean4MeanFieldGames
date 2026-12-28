# Fidelity comparison: Backward-Characteristic

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:619–655`.

For every positive spatial dimension n, the standing setting is the unit torus, with periodic lifts to R^n. H is C² and has one positive θ with θI ≤ D²_pp H ≤ θ⁻¹I at every position and momentum. Fix p, a periodic Lipschitz viscosity corrector v solving H(y,p+Dv)=Hbar(p), and a starting point x. A backward characteristic is a C¹ curve on (−∞,0] with ξ(0)=x and the calibrated action equality for every t₂<t₁≤0. L is the genuine Legendre transform sup_q(q·velocity−H(y,q)). The displayed identity has p·(ξ(t₁)−ξ(t₂))+v(ξ(t₁))−v(ξ(t₂)) on its left.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : finite Euclidean dimension | source |
| H : Hamiltonian | source |
| p : momentum | source |
| x : starting point | source |
| ξ : curve | source |
| c : freely supplied level, instantiated as Hbar(p) in source applications | typing |
| v : freely supplied function, instantiated as a corrector in source applications | typing |
| ContDiffOn ℝ 1 ξ (Iic 0) | source |
| ξ 0 = x | source |
| Every real t with t<0: bounded-above Legendre expression over all q | source |
| Every t₁ and t₂ with t₂<t₁ and t₁≤0 | source |
| IntervalIntegrable L(ξ,ξ′) on [t₂,t₁] | source |
| Calibrated action equality on [t₂,t₁] | source |

## Comparison and checks

Current body: `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean:61`. The note explicitly separates the calibrated-curve relation from the cell-solution assumptions of Theorem 6.11. Under those assumptions it characterizes exactly the source's curves; it does not assert existence for arbitrary H,v,c.

Definition body: PASS. Both p terms have the correct sign and the integral is oriented from t₂ to t₁. Integrability of L is equivalent here to integrability of L+c on a finite interval. The bounded-above condition is precisely finiteness of the genuine Legendre transform, not a restriction on an already finite Tonelli action.

Carrier/type: PASS. Whole-real-line curves represent curves on Iic 0 with unused extensions. Representative independence: PASS. Equal restrictions to Iic 0 give equal interior derivatives, equal endpoint values, and a.e.-equal integrands. Characterization: PASS for the calibrated relation explicitly described by the note. Tonelli's quadratic lower bound guarantees the supremum finite and continuous on compact velocity-position sets, so the additional guards follow in the source setting. Arbitrary choice: PASS. No curve is chosen by the predicate; the EReal-to-real Legendre conversion is protected at all interior times.

Vacuity and adversarial checks: H(y,q)=norm(q)²/2, v=0, c=norm(p)²/2, ξ(t)=x+tp satisfy it, with L=norm(velocity)²/2. If p≠0, the constant curve fails calibration at that level. The previous dangerous example H=0, p=c=v=0, ξ(t)=t in dimension one now fails the bounded-above clause, since sup_q q=+∞. The repair is logged in `docs/SPEC_CHANGES.md`, 13 December 2026, Characteristics and four challenge targets. The predicate is readable as finite calibrated action, not a weak surrogate or a hidden PDE theorem.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
