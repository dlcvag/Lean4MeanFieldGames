# Fidelity comparison: First-Exit-Time

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, Example 7.2.2,
printed p. 119, with Definition 7.1.1, pp. 116–117, and Definition 7.5.1,
p. 129. This section was written before opening the note or its Lean.

The chapter works with a time-homogeneous Itô diffusion on a probability
space, with continuous sample paths, state space R^n, deterministic starting
point x, and nonnegative time. For every open U in R^n the source defines,
path by path, tau_U(omega) = inf {t > 0 : X_t(omega) is not in U}.
The same paragraph explicitly extends this definition to every set H in R^n.
The infimum is in [0,infinity], and an empty set of exit times gives infinity.
Time zero is excluded from the set over which the infimum is taken, although
the infimum can equal zero. The definition itself imposes neither finiteness
nor measurability on tau_H. The source separately discusses the stopping-time
property: for open sets and, with the completed right-continuous filtration,
for Borel sets. That assertion is not part of the formula defining tau_H.

The variables H, omega, and the process are arbitrary within this setting;
no choice of an attained exit time is required. There is no assumption that
the initial point lies in H in the displayed definition. The formula can
therefore be evaluated even for instantaneous exit or a path that never exits.

## Comparison and verdict

Verdict: PASS

The definition preserves the strict inequality in the source, the extended
nonnegative range, and the empty-set convention. Its pathwise formulation
does not assume a stopping-time theorem. The general state space is harmless
here because no topology, measure, or Euclidean geometry is used.

The citation `MR2001996` resolves to the sixth edition in
`bibliography/mfgv10_nn.bib`. I read the relevant text and visually checked
printed pp. 116 and 119 (PDF pages 146 and 149). After opening the note,
I also checked its additional citation to printed p. 122: the source defines
tau_H^alpha by the same strict inequality t > alpha. Thus the finite starting
time parameter a represents the value of the random time at a fixed sample
point, and is not an invented starting-time convention.

### Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
| --- | --- | --- |
| Universe of `E : Type*` | typing | Allows a type for the state space. |
| `E` as an arbitrary state space | ruled (plan.md section 14, The setting) | Generality for a pathwise construction without geometry; proof of validity below. |
| `H : Set E` | source | Example 7.2.2 explicitly defines the time for any set H. |
| `a : ℝ≥0` | source | The finite value of alpha in the definition on p. 122; a=0 recovers p. 119. |
| `w : ℝ≥0 → E` | ruled (plan.md section 14, The setting) | Evaluate a process at one sample point; the same set-theoretic definition works for any path. |
| Bound variable `t : ℝ≥0` in the infimum | source | The source's time variable. |
| `a < t` | source | Exactly the strict inequality t > alpha, or t > 0. |
| `w t ∉ H` | source | The exit condition in both source formulas. |

There are no project-defined structures or bundles in this declaration's
closure to unpack. The `WithTop` and infimum constructions are upstream.

### Source against note; note against Lean

The note's Statement agrees with the source formulas on pp. 119 and 122.
It explicitly limits the helper parameter to finite a, and its Fidelity
section explains that alpha=infinity has no finite times above it and hence
gives infinity. It does not purport to define a function taking infinite a.
The separate assertions about stopping times require additional hypotheses
and are correctly absent from this definition-only note.

At `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean:39`, the body is
`sInf ((↑) '' {t : ℝ≥0 | a < t ∧ w t ∉ H})`. The coercion embeds finite
times in `WithTop ℝ≥0`; taking the infimum there, rather than in the
conditionally complete real order, gives exactly the desired extended value.
No endpoint is silently included. The prose explains that the infimum need
not be attained, so “first” does not assert membership in the exit set.

The generalization proof is direct: for any set E and map w, the displayed
subset of nonnegative times exists; its image lies in the complete lattice
`WithTop ℝ≥0` and has a unique infimum. For every finite threshold u,
the infimum is less than u exactly when some exit time lies below u.
Neither this argument nor substitution `w(t)=X_t(omega)` uses structure
on E. This reusable definition is needed for both ordinary and shifted exit
times in the registered book. The still-pending design confirmation in
`docs/SPEC_CHANGES.md:1470` is not being treated as an approval; the
generality is justified by section 14 and this independent argument.

### Separate definition checks

- **Body: PASS.** The image and infimum implement the source's formula.
- **Carrier/type: PASS.** `WithTop ℝ≥0` represents [0,infinity], including
  zero and infinity, and the input type records finite nonnegative a.
- **Independence of representatives: PASS.** This is a function of actual
  paths, not equivalence classes modulo almost-everywhere equality in time.
  Pointwise-equal paths give identical sets and infima. No stronger quotient
  invariance is claimed: changing a path at one time can change its exit time.
- **Characterization: PASS.** It is the greatest lower bound of precisely
  the exit-time set, not just a time satisfying a necessary property.
- **Arbitrary choices and junk values: PASS.** No representative is selected,
  and there is no `Classical.choose`, partial real infimum, integral, derivative,
  or division fallback. The value infinity for no exit is intentional.

### Boundary cases, readability, weak targets, and mechanical checks

For `H=Set.univ` the value is infinity. For `H=∅` and an existing path,
the value is a, since the infimum of all times strictly greater than a is a.
For `w(t)=t`, `H=[0,1]`, and a=0 the value is 1 although `w(1)` remains
in H. For `H=(0,infinity)` the same path has value infinity at a=0,
whereas the non-strict hitting-time definition would give 0. These examples
verify both the empty set and endpoint behavior described by the note.

The definition has no hypotheses that could make it vacuous. It states the
full definition, not an auxiliary lemma substituted for a source theorem.
Its binders have ordinary mathematical meanings. The compact-support,
L-infinity-duality, L1-weak-compactness, and vector-target traps do not arise:
there are no integration, duality, compactness, or vector-space claims here.

For the mechanical warning check, I read this target's existing exported
entry and ran the actual `coherence.disguised_theorems` function used by
`mfg.py coherence`, restricted to the six audited notes. It returned no
warnings. This target's local closure contains only `firstExitTime`, not
a parameterless proposition. I did not run the full coherence command:
its `ensure_current` path can rebuild and write, outside this audit's scope.
This is a statement-fidelity audit, not a new compilation or proof receipt.

Form validation: `mfg.py audit-form` passed for this comparison.
