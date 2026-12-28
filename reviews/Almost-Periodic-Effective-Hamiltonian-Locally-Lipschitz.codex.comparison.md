# Fidelity comparison: Almost-Periodic-Effective-Hamiltonian-Locally-Lipschitz

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter-almostperiodic.tex:95–121,618–627`, corollary `cor: AP H bar locally Lipschitz`. H(y,p) is continuous; for every R>0 its translates in y are relatively compact in BUC(Rⁿ×closedBall(0,R)); H tends uniformly in y to +∞ as |p|→∞. For each R>0 there is C_R>0 controlling |H(y,p)−H(y,q)|≤C_R|p−q| for all y and p,q in the open R-ball. The effective Hamiltonian defined by the discounted limit is locally Lipschitz. The local constant can depend on H and the momentum radius, not on y or individual p,q. No convexity is assumed.

## Comparison and verdict

Verdict: PASS

The source, note and `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonianLipschitz.lean:31` agree, including the strict positivity of C_R, open momentum balls, and spatial uniformity. No convexity, corrector existence assumption, or Lipschitz estimate for the effective Hamiltonian is hidden in hH. Its only fields, read in `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean:38`, are almost periodicity and uniform coercivity. The nested almost-periodic definition is at `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:50`. Its bounded continuous representative, uniform continuity and compact translate closure express precisely the source’s relative compactness in BUC. Compactness in the bounded-continuous ambient space is equivalent here because uniformly continuous functions are closed in its uniform norm. Continuity of H jointly follows locally from those slab restrictions.

Definition audit: body PASS, carrier PASS, representative independence PASS, characterization PASS, choice independence PASS under the theorem’s hypotheses. The effective Hamiltonian at `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean:67` is `Classical.epsilon` of the genuine approximate-cell-constant predicate, not a supplied arbitrary function. Both boundedness and uniform continuity are required of the correctors, and the lower and upper viscosity inequalities have the correct c±δ signs. Existence and uniqueness are established by `lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean:288`; lines 298–312 identify epsilon with that unique constant. These match the source’s Theorem 5.7 and Definition 5.8 at `chapter-almostperiodic.tex:238–289`. The choice implementation is recorded in `docs/SPEC_CHANGES.md` under 13 December 2026. No fallback value is reached under hH. The representative h is forced to equal H on its entire domain and cannot alter the definition.

Proof/dependence check: for momenta p,q in a fixed bounded ball, approximate correctors have a common gradient bound by coercivity and the bounded range of H(y,p) there. Apply hLip on the enlarged ball containing p+Dw and q+Dw, compare subsolutions to the effective constant, send δ to zero, and exchange p and q. This gives `abs(Hbar(p)−Hbar(q)) ≤ C_enlarged * ‖p−q‖`. The constant depends on H and the original radius, not on y or individual momenta. Mathlib’s `LocallyLipschitz` asks exactly for local neighbourhood bounds; it does not accidentally assert global Lipschitz continuity. This is the whole source corollary, not a conditional estimate assuming its conclusion.

Nonvacuity: H(y,p)=‖p‖ gives singleton translate families, uniform coercivity and hLip with C=1; zero correctors identify Hbar(p)=‖p‖. The n=0 case reduces to a function on a singleton. There is no integral or division. Viscosity derivatives are tests, not an unguarded fderiv of a nonsmooth corrector. The known compact-support, L∞ duality, vector-target and L¹ weak-compactness traps are absent.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H` | source |
| `hH : IsAlmostPeriodicCoerciveHamiltonian H` | standing |
| `hH.almostPeriodic` | standing |
| Within `almostPeriodic`: every R>0 | standing |
| Within `almostPeriodic`: bounded continuous representative h on ℝⁿ×closedBall(0,R) | standing |
| Within `almostPeriodic`: h(y,p)=H(y,p) for every y,p in the slab | typing |
| Within `almostPeriodic`: `UniformContinuous h` | standing |
| Within `almostPeriodic`: compact closure of the range of translates | standing |
| `hH.coercive`: every M, some R, all y,p beyond R | standing |
| `hLip`: every real R>0 | source |
| `hLip`: some C>0 depending on R | source |
| `hLip`: all y,p,q, p and q in the open R-ball, the stated difference bound | source |
| Cell-constant predicate: every δ>0, some approximate corrector w | source |
| Approximate corrector w: bounded range | source |
| Approximate corrector w: uniform continuity | source |
| Approximate corrector w: upper viscosity bound H(y,p+Dw)≤c+δ | source |
| Approximate corrector w: lower viscosity bound c−δ≤H(y,p+Dw) | source |
| Super/subdifferential tests: all points, test momenta and positive local errors | source |
| Output local neighbourhood and Lipschitz constant at each momentum | source |


## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
