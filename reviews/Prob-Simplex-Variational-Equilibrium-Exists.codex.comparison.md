# Fidelity audit: Prob-Simplex-Variational-Equilibrium-Exists

## Source reconstruction (written before reading the statement or Lean)

Checked `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`,
section 2.4, lines 779–841, definitions `def:prelim`, theorem
`thm:monotone.abstract-weak`, remark `rmk:hemicontinuous-upgrade`.
The canonical bibliography key is `ferreiraSolvingMeanFieldGames2025` (2026 publication).
For every reflexive real Banach space X, nonempty convex K subset X, and
monotone coercive A:K→X', there exists u in closure(K) such that for every
v in K, <A(v),v-u> ≥ 0. The bounded-K case is explicitly handled at the
start of the proof. If u belongs to K and A is hemicontinuous, the remark
upgrades this to <A(u),v-u> ≥ 0 for every v in K. Continuity implies the
required hemicontinuity; compact convex K is closed and bounded. The source
here asserts existence, not uniqueness. Strict monotonicity would give
uniqueness by testing two solutions against one another and adding.
The solution may depend on K and A, but not on the universally quantified
test v. No constants, PDE data, differentiability, or integrability enter
this abstract result. A finite nonempty state space gives a compact,
nonempty convex probability simplex, with the coordinate pairing identifying
its ambient finite-dimensional space with its dual.

Verdict: PASS

This is a correctly disclosed finite-state restriction of the source's
bounded-convex-set existence argument and hemicontinuity upgrade. The note,
actual theorem in `lean/MFG/FiniteState/Existence.lean:67`, and the expanded
predicates agree. It does not claim the full Banach-space theorem.

## Binder and definition inventory

No project-defined structures or bundles occur. The following includes the
binders inside the project predicates, not just the outer theorem.

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| `ι : Type u_1`, finite state labels | ruled (plan.md section 7, declared restricted cases; finite-state specialization) |
| `[Fintype ι]` | ruled (plan.md section 7, declared restricted cases; finite-dimensional simplex) |
| `[Nonempty ι]` | source |
| `A : (ι → ℝ) → ι → ℝ`, coordinate realization of the dual-valued operator | typing |
| `hCont : ContinuousOn A (ProbSimplex ι)` | ruled (plan.md section 7, declared restricted cases; continuity implies source hemicontinuity) |
| `hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A` | source |
| Existential `m_star : ι → ℝ` | source |
| `m_star ∈ ProbSimplex ι` | source |
| Universal test `ν : ι → ℝ` | source |
| Test membership `ν ∈ ProbSimplex ι` | source |
| Summation index `i : ι` | typing |
| `ProbSimplex` parameter `ι` and its `Fintype` instance | typing |
| `ProbSimplex` bound point `m : ι → ℝ` | typing |
| Coordinate `i` and `0 ≤ m i` for every i | ruled (plan.md section 7, declared simplex specialization) |
| `sum_i m i = 1` | ruled (plan.md section 7, declared simplex specialization) |
| Monotonicity predicate parameters `ι`, `Fintype ι` | typing |
| Monotonicity predicate domain `K` | source |
| Monotonicity predicate operator `F` | source |
| Monotonicity bound point `m₁` | source |
| `m₁ ∈ K` | source |
| Monotonicity bound point `m₂` | source |
| `m₂ ∈ K` | source |
| `0 ≤ sum_i (F m₁ i-F m₂ i)(m₁ i-m₂ i)` | source |

## Source against note; independent argument

The source has X reflexive, K convex nonempty, and a dual-valued monotone
operator. Its proof explicitly supplies the bounded-K case before invoking
coercivity for unbounded domains. In this note K is a nonempty compact
polytope, so omitting coercivity is justified by that bounded case, not by
silently deleting an essential hypothesis. Applying it gives m in K with
<A(v),v-m>≥0. For any ν in K and t in (0,1], set v=m+t(ν-m). Divide by t
and use continuity on K as t tends to zero. This gives <A(m),ν-m>≥0.
Thus the source against note comparison passes under section 7's declared
restricted-case rule. The finite setting and continuity restriction are
visible in the Statement and the Fidelity section calls it a specialization.

`IsLasryLionsMonotoneOn` (Spec line 163) has exactly the source's two-point
nonnegative pairing. Its body, carrier, representative independence,
characterization, and independence of arbitrary choice all PASS.
Non-vacuity: on any nonempty finite ι, A=0 is continuous and monotone and
all simplex points satisfy the conclusion. A=id is another nontrivial
example. With one state, the simplex has one point; with zero states it is
empty, and the explicit Nonempty hypothesis correctly excludes that case.

## Definitions, quantifiers, and safety checks

`ProbSimplex` in `lean/MFG/Spec/FiniteState/Basic.lean:49` is exactly
{m : ι→ℝ : (∀ i, 0≤m i) ∧ sum_i m i=1}. Body: PASS. Carrier/type: PASS
(finite real coordinate space). Representative independence: PASS (ordinary
functions, equality is pointwise). Characterization: PASS (precisely
nonnegative unit mass, including its boundary). Arbitrary choice: PASS
(no choice or fallback in the definition). The universe and enumeration
instance do not affect its mathematical meaning. It is the convex hull of
the coordinate unit vectors; one such vector exists by Nonempty.

The theorem's solution depends on ι and A, not on the test vector ν.
Membership and the inequality are inside the existential; the universal
quantifier on ν follows it. The sign is the cost-minimizing convention
<A(m),ν-m>≥0, and A is evaluated at m, not at ν. No smoothness, full-domain
continuity, positivity of every mass coordinate, or equality A(m)=0 is
silently assumed. Extending A to the ambient space is harmless: all its
values and continuity tests used by the statement are restricted to the
simplex. There is no integral, derivative, division, norm degeneracy,
quotient representative, or choice-defined constant in its conclusion.

This is a finite-dimensional variational inequality, not a theorem about
solutions of a time-dependent MFG system. It is readable as stated and is
not substituting an auxiliary conclusion for a claimed PDE solution.
The compact-support, L-infinity duality, arbitrary vector-target, and
L1 weak-compactness traps do not arise. In finite dimension the coordinate
dual pairing is legitimate; no infinite-dimensional dual identification is
being made.

The Fidelity paragraph's reason for having no challenge is stale:
`ProbSimplex` and the monotonicity predicates are now in `Spec/FiniteState/Basic.lean`,
re-exported by `Basic.lean`; see the relocation in `docs/SPEC_CHANGES.md`.
This is a documentation issue, not a change to the statement. No challenge
was provided or claimed checked in this audit, and no build was run.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` emitted no warning
for this note, including no argument-free Prop warning. Independently, the
local statement closure consists of the explicit parameterized simplex and
monotonicity definitions above; there is no hidden fixed proposition.
The command exited 1 because the built book and status editions are stale;
it also reported other notes' open tasks and a global backlog of 422 upstream
notes. These are not logical premises and were not changed.
