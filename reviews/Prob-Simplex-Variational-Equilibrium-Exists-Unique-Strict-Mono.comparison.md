# Fidelity comparison: Prob-Simplex-Variational-Equilibrium-Exists-Unique-Strict-Mono

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Ferreira–Gomes–Üçer, local literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, subsection Monotone Operator Theory, thm:monotone.abstract-weak and rmk:hemicontinuous-upgrade: nonempty convex K in a reflexive Banach space, monotone coercive A, weak VI existence; bounded K handled directly, and hemicontinuity upgrades a solution in K to the strong VI. The cited theorem and remark do not themselves state uniqueness. Independent uniqueness deduction: if A is strictly monotone on K, testing two strong VI solutions against each other yields ⟨A(u)-A(v),u-v⟩≤0, forcing u=v. On a nonempty finite-state simplex, compactness supplies boundedness/closedness and continuity supplies hemicontinuity. The unique witness depends on A and the state space.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: FAIL — The theorem is mathematically correct, but its extra uniqueness conclusion is an unlabelled project corollary, not stated by the cited theorem and remark.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| ι : Type* | typing | Labels for the finite real coordinates. |
| [Fintype ι] | ruled | plan.md §7 restricted cases: explicitly disclosed finite-dimensional probability-simplex specialization of the reflexive-space source. |
| [Nonempty ι] | source | Implements the source nonempty constraint set, witnessed by a coordinate unit mass. |
| A : (ι → ℝ) → (ι → ℝ) | typing | Coordinate representation of a dual-valued map; its values outside the simplex impose no restriction. |
| hCont : ContinuousOn A (ProbSimplex ι) | ruled | plan.md §7 restricted cases: the note explicitly chooses continuous operators, hence the hemicontinuity required by the source remark. |
| ProbSimplex: ∀ i, 0≤m i | standing | Nonnegative finite probability weights. |
| ProbSimplex: sum i, m i = 1 | standing | Mass-one normalization. |
| m_star, existential, and m_star∈ProbSimplex | source | One constrained solution, chosen before all test distributions. |
| ν : ι → ℝ, ν∈ProbSimplex, universal | source | All constrained test points in the strong VI. |
| i : ι in every finite sum | typing | Coordinates of the dual pairing. |
| hStrictMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) A | ruled | plan.md §7 restricted cases: explicitly advertised restriction to strict monotonicity; this does not by itself certify the extra source-attributed conclusion. |
| hStrictMono: m₁∈ProbSimplex and m₂∈ProbSimplex, universally quantified | standing | Pairs of constrained probability vectors. |
| hStrictMono: m₁ ≠ m₂ | standing | Only distinct pairs are tested strictly. |
| hStrictMono: 0<sum i, (A m₁ i−A m₂ i)(m₁ i−m₂ i) | standing | The standard strict monotonicity condition stated in the note. |
| uniqueness: every m satisfying membership and all VI tests equals m_star | typing | Expansion of ∃!; this is the extra conclusion whose source attribution fails. |

## Source against note

The cited FGU theorem states existence of a weak VI solution and the cited remark upgrades it to a strong solution. Neither states uniqueness or a strict-monotonicity result. A restriction of their hypotheses is legitimate, but the note adds a new uniqueness conclusion and calls the result a “Strict-monotonicity specialization” without saying it is an additional project corollary with no printed source. Under plan.md §7, project consequences can be approved with an independent proof, but Fidelity must say they have no printed source and the note must carry `project-lemma`. This note does neither. Supply an actual uniqueness citation, or identify the derived project corollary and tag it.

Counterexample to treating the cited existence theorem itself as a uniqueness theorem: take X=ℝ², K its probability simplex and A=0. The bounded-set existence argument and hemicontinuity upgrade apply, but every m∈K solves the VI, including (1,0) and (0,1). If one insists on the source's global coercivity wording rather than its bounded-case proof, take K=X and A(x₁,x₂)=(max(x₁−1,0)+min(x₁,0),x₂); it is continuous, monotone and coercive, and every (t,0), 0≤t≤1, is a VI solution. These examples fail strict monotonicity, as they must. **There is no counterexample to the audited theorem with its actual strict hypothesis; this FAIL concerns attribution and required project-corollary disclosure.**

## Note against Lean and independent proof

The Statement and actual signature in `MFG/FiniteState/Existence.lean` agree, including uniqueness among vectors satisfying BOTH membership and every test inequality. Strict monotonicity implies ordinary monotonicity (equal points give zero), so the preceding compact-simplex VI argument proves existence. If m and n solve the strong VI, test m with n and n with m, then add: (A(m)−A(n))·(m−n)≤0. Strict positivity for distinct m,n forces equality of the two vectors. This also shows the added claim is a correct elementary consequence, rather than a defect in its proof.

The unique distribution depends on ι and A, independently of the test ν. Non-vacuity: A=id is continuous and strictly monotone since the pairing is sum (m_i−n_i)², positive for distinct vectors. On the simplex its unique VI solution is the uniform distribution. Singleton ι is allowed: strict monotonicity is vacuous on a singleton constraint set but uniqueness is then genuine.

## Definitions, witnesses, and traps

Inspected `lean/MFG/Spec/FiniteState/Basic.lean`. ProbSimplex is exactly {m : ι→ℝ : (∀ i, 0≤m_i) ∧ sum m_i=1}. IsLasryLionsMonotoneOn expands to the nonnegative dot product of the difference of values with the difference of points, for all pairs IN the set. Its strict version requires strict positivity only for distinct pairs. These are predicates, not structures hiding extra fields. Their complete logical components are listed in the table.

Definition body PASS: the sums and inequalities have the intended signs. Carrier PASS: all real coordinate functions, with finite-dimensional topology; no positivity required outside the simplex. Representatives PASS: no quotient, all equalities are ordinary pointwise equalities. Characterization PASS: precisely the simplex and the stated monotonicity properties. Arbitrary-choice PASS: no selected distribution, extension or default changes any definition. The note's location claim is stale: the definitions are now in Spec, re-exported from Basic. No challenge is supplied.

The vector type uses the sup norm, which defines the usual finite-dimensional topology; the displayed dot product is a dual pairing and does not pretend to be that norm's inner product. No integral, derivative, division, support assumption, L∞ duality claim or weak-L¹ compactness argument occurs. These targets concern finite-state variational inequalities, not existence of an entire forward-backward MFG ODE system.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
