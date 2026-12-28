# Fidelity comparison: Viscosity-Solution-Translation-Invariance

Auditor: codex (OpenAI). Date: 2026-12-04.

## Source premises recorded before reading the note or Lean

Sources were read from the main checkout's `literature/` at
`literature/`;
this worktree has no literature directory. No other auditor's comparison was read.

Tran, chapter1-HJ.tex lines 1790–1864, proof of the Lipschitz estimate,
Step 2: H(x,p) is independent of t and u, u solves u_t+H(x,Du)=0 for t>0,
and for every fixed s>0 the function v(x,t)=u(x,t+s) solves the same PDE
with new initial data u(x,s). Constant vertical shifts preserve the PDE and
are used immediately in comparison. The enclosing theorem assumes global
Lipschitz bounds on H in p and weighted Lipschitz bounds in x, uniform
continuity and boundedness on momentum balls, uniform coercivity in p,
and bounded C¹ initial data. Those hypotheses ensure existence and Lipschitz
bounds; the stated invariances themselves follow directly by translating tests.
The shift and added constant are given, not existentially chosen. This source
step is not the whole Lipschitz-estimate theorem.

## Audited declarations

- `PDEBase.HamiltonJacobi.isViscositySolution_timeShift`
- `PDEBase.HamiltonJacobi.isViscositySolution_add_const`

## Verdict and source-to-note comparison

Verdict: PASS

Tran Theorem 1.36, proof Step 2, chapter1-HJ.tex:1843–1854, explicitly
translates time and then uses constant translates in comparison. The note
honestly identifies these as steps of the proof, not a separate printed
regularity theorem. The source chapter hash matches the registered manifest.
Although `sources: []` lacks a bibliography key, the checked Fidelity citation
identifies the source exactly. The surrounding coercivity, Lipschitz and
initial-data assumptions construct and bound the solution; they are not
needed to translate the PDE tests. The note discloses that separation.

## Binder inventory

All outer binders of both requested lemmas are listed individually. Each
input and output solution is a conjunction, whose two complete test-binder
patterns appear below. For the time-shift output the time set in those rows
is (0,T), and for its input it is (0,T+s); for constant shift both are I.

In expanded predicate rows, `u` denotes the function argument of that
occurrence (for example `uk k`, `v`, `u-v`, or the translated function),
and the I in each row denotes its displayed time set. Each shared row applies
to every named declaration with that identical binder; no hypothesis is inferred
from a proof-internal helper.

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| Time shift `d : ℕ` | standing | Finite Euclidean space. |
| Time shift `T : ℝ` | ruled | Finite cylinder form of the half-line argument; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time shift `s : ℝ` | source | The prescribed forward translation. |
| Time shift `hs : 0 ≤ s` | ruled | Includes the identity shift s=0 as well as the source s>0; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time shift `H₀ : (E →L[ℝ] ℝ) → E → ℝ` | ruled | Autonomous scalar Hamiltonian, with unnecessary existence/regularity assumptions removed; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time shift `u : ℝ × E → ℝ` | source | The given solution. |
| Time shift `hu` on (0,T+s) | source | Solution on the cylinder needed by the translated contacts. |
| Constant shift `d : ℕ` | standing | Finite Euclidean space. |
| Constant shift `I : Set ℝ` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| Constant shift `H : ℝ → E → (E →L[ℝ] ℝ) → ℝ` | ruled | Time dependence allowed, but no solution-value argument; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Constant shift `u : ℝ × E → ℝ` | source | The given solution. |
| Constant shift `c : ℝ` | source | Any prescribed additive constant. |
| Constant shift `hu : IsViscositySolution I H u` | source | Both PDE test inequalities. |
| Each `hu.1` | source | Upper-test hypothesis. |
| Each `hu.2` | source | Lower-test hypothesis. |
| Each solution conclusion upper component | source | Upper-test conclusion for the explicitly transformed function. |
| Each solution conclusion lower component | source | Lower-test conclusion for the explicitly transformed function. |
| Time-shift input upper conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Time-shift input upper conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time-shift input upper conditions `t₀ : ℝ` | source | Every test time. |
| Time-shift input upper conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Time-shift input upper conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Time-shift input upper conditions `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| Time-shift output upper conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Time-shift output upper conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time-shift output upper conditions `t₀ : ℝ` | source | Every test time. |
| Time-shift output upper conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Time-shift output upper conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Time-shift output upper conditions `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| Time-shift input lower conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Time-shift input lower conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time-shift input lower conditions `t₀ : ℝ` | source | Every test time. |
| Time-shift input lower conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Time-shift input lower conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Time-shift input lower conditions `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |
| Time-shift output lower conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Time-shift output lower conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Time-shift output lower conditions `t₀ : ℝ` | source | Every test time. |
| Time-shift output lower conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Time-shift output lower conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Time-shift output lower conditions `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |
| Constant-shift input upper conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Constant-shift input upper conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Constant-shift input upper conditions `t₀ : ℝ` | source | Every test time. |
| Constant-shift input upper conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Constant-shift input upper conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Constant-shift input upper conditions `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| Constant-shift output upper conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Constant-shift output upper conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Constant-shift output upper conditions `t₀ : ℝ` | source | Every test time. |
| Constant-shift output upper conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Constant-shift output upper conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Constant-shift output upper conditions `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| Constant-shift input lower conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Constant-shift input lower conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Constant-shift input lower conditions `t₀ : ℝ` | source | Every test time. |
| Constant-shift input lower conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Constant-shift input lower conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Constant-shift input lower conditions `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| Constant-shift output lower conditions `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Constant-shift output lower conditions `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Constant-shift output lower conditions `t₀ : ℝ` | source | Every test time. |
| Constant-shift output lower conditions `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Constant-shift output lower conditions `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Constant-shift output lower conditions `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |


## Note-to-Lean and independent proof sketch

The two signatures in `CauchyLipschitz.lean:60` and `:116` match the two
numbered Statements. Their signatures are text-identical to the respective
`Challenges/PDEBase/HamiltonJacobi/CauchyLipschitz.lean` targets after
whitespace normalization. The challenge imports only Mathlib and the
viscosity Spec. Other regularity targets in that file are outside this audit.

For time translation, take a contact (t₀,x₀) for w(t,x)=u(t+s,x).
Since 0<t₀<T and s≥0, 0<t₀+s<T+s. A neighborhood of the first contact
translates to a neighborhood of the second, and ψ(t,x)=φ(t-s,x) is a global
C¹ test there. Its time and space derivatives at (t₀+s,x₀) equal those of
φ at (t₀,x₀). H₀ ignores time, so the upper and lower inequalities transfer.
For a constant translate, (u+c)-φ and u-φ differ by the same constant at
all points. Thus they have exactly the same relative extrema on every
I×ℝ^d; the same test φ and its derivatives can be used unchanged.
These arguments justify the section 14 generalizations and the arbitrary-I
constant-shift form under the explicit 3 December ruling. No continuity of
u or H is needed for either direct transfer.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

## Dependence, endpoints and traps

There is no existential witness: output functions are exactly u(t+s,x) and
u(t,x)+c, for the prescribed s,c, with the same Hamiltonian. No bound is
allowed to depend on a hidden test. The time-shift domain is correctly
shortened. There is no claim that the original initial datum is preserved;
the new time trace, if present, is u(s,x). T≤0 gives an empty conclusion
cylinder, as the note explicitly says; T>0, s=0 or s>0 and H₀=u=0 give
nonempty examples. For arbitrary-I constant shift, choose I=(0,1), u=0,
H=0 to witness satisfiability, without asserting existence on every closed set.
The allowed endpoint s=0 is the identity map and entails no loss of coverage.

The derivatives are of C¹ tests, so no zero fallback is being used. The
Hamiltonian type genuinely excludes dependence on u; additive invariance
would generally be false if that argument were present. There are no
integrals, divisions, weak L¹ compactness claims, scalar-duality assumptions,
representative choices or compact-support traps. These readable statements
prove the advertised invariances, not the full Lipschitz theorem or a weaker
lemma mislabeled as that theorem. Misprint rows 6 and 26 in Tran's register
concern labels and Step 1's barrier respectively, not these two test-transfer
steps, and are not silently corrected in these targets.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing warnings with `PermissionError: Operation not permitted`
opening `~/WorkLocal/lean4mfg/memory.lock`. Thus this report does
not claim a successful coherence run or an empty mechanically computed warning
list. The shared lock was not bypassed. The statement closure was checked
manually: its only project-defined predicates are `IsViscositySubsolution`,
`IsViscositySupersolution` and, where used, their conjunction
`IsViscositySolution`. Each has arguments d,I,H,u. None is a zero-argument
Prop, a hidden theorem assumption, or a structure with unexamined fields.
The remaining carriers, derivatives, topology and linear maps are Mathlib
objects. This addresses the disguised-theorem test in
`tools/coherence.py:disguised_theorems` by source inspection; machine-wide
coherence remains unverified. No compilation or kernel replay was requested
or performed, and generated formal-status labels are not treated as proof of
fidelity. No other auditor's comparison was consulted.
