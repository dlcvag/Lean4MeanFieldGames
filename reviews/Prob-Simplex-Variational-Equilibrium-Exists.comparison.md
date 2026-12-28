# Fidelity comparison: Prob-Simplex-Variational-Equilibrium-Exists

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Ferreira–Gomes–Üçer, local literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, subsection Monotone Operator Theory, definition def:prelim, theorem thm:monotone.abstract-weak and remark rmk:hemicontinuous-upgrade. For every reflexive Banach space X, nonempty convex K⊆X and monotone coercive A:K→X′, there exists u in closure K with ⟨A(v),v-u⟩≥0 for EVERY v∈K. For bounded K the proof explicitly invokes Debrunner–Flor without an effective coercivity condition. If u∈K and A is hemicontinuous, the remark upgrades this to ⟨A(u),v-u⟩≥0 for all v∈K. A compact finite-state probability simplex is a closed bounded special case; continuous A is hemicontinuous. A solution can depend on the state space and A, never on the test v.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The note explicitly states the finite-simplex continuous specialization and preserves the strong VI conclusion.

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
| hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A | source | Source monotonicity under the coordinate dual identification. |
| hMono: m₁∈ProbSimplex and m₂∈ProbSimplex, universally quantified | source | Only pairs in the convex constraint set are tested. |
| hMono: 0≤sum i, (A m₁ i−A m₂ i)(m₁ i−m₂ i) | source | Exactly the source monotonicity inequality. |

## Comparison and independent specialization proof

The local FGU TeX theorem is the weak VI in closure K and the next remark gives the strong VI when the solution belongs to K and A is hemicontinuous. Its proof explicitly gives the bounded-K case; compact simplex K is bounded and closed, so neither a coercivity-at-infinity assumption nor a closure gap is lost. The note names the finite-state specialization in both title/Statement and Fidelity; it does not claim to cover arbitrary reflexive spaces. Continuity is explicitly stronger than the source's hemicontinuity and is admissible as this disclosed restricted case under §7.

Independent proof: K is the nonempty convex hull of finitely many coordinate unit masses. Identify A(m) with the linear functional v↦sum A_i(m)v_i, continuous in finite dimension. Source monotonicity and the bounded convex-set existence argument give m∈K with A(v)·(v−m)≥0 for every v∈K. For any ν∈K set v_t=(1−t)m+tν. For t>0 divide by t, then use continuity as t↓0 to obtain A(m)·(ν−m)≥0. The actual signature in `MFG/FiniteState/Existence.lean` has A at m_star, not at ν, exactly as the note says.

Witness dependencies: m_star may depend on ι and A, not on ν. No rates or uniform constants are asserted. Non-vacuity: choose any nonempty finite type and A=0; every probability vector is a solution. For A=id the uniform vector solves the VI. With an empty index type the simplex is empty and existence would fail, so Nonempty is essential.

## Definitions, witnesses, and traps

Inspected `lean/MFG/Spec/FiniteState/Basic.lean`. ProbSimplex is exactly {m : ι→ℝ : (∀ i, 0≤m_i) ∧ sum m_i=1}. IsLasryLionsMonotoneOn expands to the nonnegative dot product of the difference of values with the difference of points, for all pairs IN the set. Its strict version requires strict positivity only for distinct pairs. These are predicates, not structures hiding extra fields. Their complete logical components are listed in the table.

Definition body PASS: the sums and inequalities have the intended signs. Carrier PASS: all real coordinate functions, with finite-dimensional topology; no positivity required outside the simplex. Representatives PASS: no quotient, all equalities are ordinary pointwise equalities. Characterization PASS: precisely the simplex and the stated monotonicity properties. Arbitrary-choice PASS: no selected distribution, extension or default changes any definition. The note's location claim is stale: the definitions are now in Spec, re-exported from Basic. No challenge is supplied.

The vector type uses the sup norm, which defines the usual finite-dimensional topology; the displayed dot product is a dual pairing and does not pretend to be that norm's inner product. No integral, derivative, division, support assumption, L∞ duality claim or weak-L¹ compactness argument occurs. These targets concern finite-state variational inequalities, not existence of an entire forward-backward MFG ODE system.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` (without `--write`) printed no warning specific to this statement and no nullary-Prop warning for these targets. It failed on an out-of-date built book, with unrelated task-status warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; it also reported 388 upstream declarations without notes globally. No files were regenerated. No build or fresh kernel replay, audit registration, approve/review command, or git write was performed.
