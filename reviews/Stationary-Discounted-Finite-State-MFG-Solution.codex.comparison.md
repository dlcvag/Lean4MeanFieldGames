# Fidelity audit by codex

## Source premises reconstructed before opening Lean

Audit scope: this definition only, with no challenge. No other system's comparison was read.
Citation discovery exposed excerpts of the notes before this source reconstruction; the full
notes and all Lean definitions were opened only after the reconstruction below was written.
Sources were checked in `literature/`
(the auditing worktree has no `literature/` directory). Bibliography keys were checked against
`bibliography/mfgv10_nn.bib`.

There is no printed discounted finite-state system in the two identified sources.
Gomes, Mohr and Souza (2013), `papers/GomesMohrSouza2013/AMO-2013-published.pdf`,
§2.12, Definition 3, (29), p. 117 defines an ergodic triple in S^d x R^d x R:
sum_j m_j alpha*_i(Delta_j u,m,j)=0 and h(Delta_i u,m,i)=kappa for every i.
The generator and minimized Hamiltonian are linked by §§2.2–2.4; m is a probability
vector and u is unnormalized. Ferreira, Gomes and Ucer, revised manuscript
`papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (and corresponding PDF),
§1, Problem 1.1, (1.1), specifies a continuum torus problem:
-u-H(x,Du,m)+V=0, m-div(m D_pH(x,Du,m))-1=0, with m>=0, unit discount
and uniform inflow. H is a given measurable Hamiltonian on T^d x R^d x (0,infinity),
with its actual p-gradient and continuity in (p,m) almost everywhere; the source
explains extensions of H and mD_pH at m=0. These equations do not themselves
supply a finite-state theorem or definition. Any proposed finite-state discounted
predicate must be identified as a project construction and checked algebraically,
including the sign of inflow/outflow and normalization. It must not claim the
continuum existence or regularity conclusions.

## Verdict and scope

Verdict: PASS

This is explicitly a **project definition with no printed finite-state source**,
with the required `project-lemma` tag. The title and Statement describe an equation
system with unrestricted discount and data. The independent derivation below checks
its signs and intended use; no continuum or finite-state existence theorem is claimed.

## Binder and hypothesis table

The two cited sources motivate the construction, but do not print this predicate.
The construction is allowed under plan.md section 7's project-lemma rule, with the proof
sketch below. General real parameters are explicit and use section 14's concrete-equation
setting. No structure hides a positivity or Markov condition.

| Binder or hypothesis | Classification |
| --- | --- |
| `ι : Type*`, arbitrary finite state labels | ruled (plan.md section 14, concrete finite-state carrier) |
| `[Fintype ι]` | typing |
| `β : ℝ`, unrestricted discount parameter | ruled (plan.md section 7 project-lemma rule; section 14 explicit equation generalization) |
| `H : ι → (ι → ℝ) → ℝ`, reduced Hamiltonians | ruled (plan.md section 7 project-lemma rule) |
| `Q : ι → (ι → ℝ) → ι → ℝ`, supplied rate data | ruled (plan.md section 7 project-lemma rule) |
| `F : (ι → ℝ) → ι → ℝ`, population coupling | ruled (plan.md section 7 project-lemma rule) |
| `m₀ : ι → ℝ`, arbitrary reference vector | ruled (plan.md section 7 project-lemma rule; section 14 explicit data generalization) |
| `u : ι → ℝ` | ruled (plan.md section 7 project-lemma rule) |
| `m : ι → ℝ` | ruled (plan.md section 7 project-lemma rule) |
| `m ∈ ProbSimplex ι` | source |
| `ProbSimplex` carrier `ι` | source |
| `ProbSimplex` finite enumeration | typing |
| `ProbSimplex` vector binder `m` | source |
| Simplex coordinate binder `i : ι` | source |
| Simplex field `∀ i, 0 ≤ m i` | source |
| Simplex summation binder `i : ι` | source |
| Simplex field `∑ i, m i = 1` | source |
| HJ state binder `i : ι` | ruled (plan.md section 7 project-lemma rule) |
| HJ clause `β * u i + H i (stateDiff u i) = F m i` | ruled (plan.md section 7 project-lemma rule) |
| Balance destination binder `i : ι` | ruled (plan.md section 7 project-lemma rule) |
| Balance departure summation binder `j : ι` | ruled (plan.md section 7 project-lemma rule) |
| Balance clause `β * (m i - m₀ i) = ∑ j, m j * Q j (stateDiff u j) i` | ruled (plan.md section 7 project-lemma rule) |
| `stateDiff` carrier `ι` | typing |
| `stateDiff` vector input `u` | source |
| `stateDiff` base index `i` | source |
| `stateDiff` output index `j`, with value `u j - u i` | source |

## Source against note; note against Lean

The 2013 source's Definition 3 is ergodic and has kappa, not a discounted balance
law. FGU Problem 1.1 is a torus PDE with unit discount and uniform inflow, not a
finite-state source. The note distinguishes these precisely and retains the canonical
FGU bibliography key although the revised/published paper is dated 2026. Its
`project-lemma` tag and Fidelity meet the project's no-printed-source disclosure rule.
The updated docstring at `lean/MFG/Spec/FiniteState/Basic.lean:147` also disclaims
a printed source and a positivity condition on beta.

Unfolding the body gives exactly simplex membership, beta*u+H=F and
beta*(m-m0)=Q^T m, with Q's row evaluated on Delta_j u. In particular the beta
multiplies **both** m and m0; the influx is beta*m0, not m0 alone for general beta.
Only m, not m0, is required to be a probability vector. No sign condition on beta,
row-stochasticity, or relation between H and Q is hidden in another definition.

Independent project derivation: for a fixed admissible control row a with zero
row sum, the generator acts by sum_j a_j(u_j-u_i). Discounted dynamic programming
has beta*u_i=min_a(c_i(a)+sum_j a_j(u_j-u_i))+F_i(m). With reduced H=-min_a(...),
this becomes beta*u_i+H_i(Delta_i u)=F_i(m). With optimal generator Q, the forward
population dynamics with killing at rate beta and replenishment beta*m0 are
m'=Q^T m-beta*m+beta*m0; setting m'=0 gives the exact balance clause. This is
also the sign of the continuum analogue: drift -D_pH has forward generator
+div(m D_pH), hence beta*(m-m0)=div(m D_pH). For beta>0 and source-admissible
data it has the stated interpretation. For arbitrary beta,H,Q,m0 it remains the
explicit algebraic equation system, without the optimal-control interpretation.
Finite reindexing preserves this construction.

Summing the balance law for a Markov Q gives beta*(1-sum_i m0_i)=0. If beta≠0,
it forces mass one for m0 but not its nonnegativity. For example beta=1,
m=(1/2,1/2), Q=((-4,4),(0,0)) gives Q^T m=(-2,2) and m0=(5/2,-3/2).
This checks that the note correctly refuses to infer probability inflow from the
balance law alone.

## Definition checks, separately

- **Body: PASS.** The proposed discounted HJ and influx/exit balance have the correct signs.
- **Carrier/type: PASS for the equation system.** beta<=0 and arbitrary m0 are explicitly
  allowed, and only m is constrained to be a probability vector.
- **Representatives: PASS.** No quotient or representative selection occurs. In contrast
  to the ergodic system, adding a constant to u changes beta*u unless beta=0; the
  definition appropriately uses the full value vector.
- **Characterization: PASS as a project definition.** It is exactly the algebraic
  construction derived above, and not merely one consequence of it. It does not
  claim equivalence to a printed discounted finite-state definition.
- **Arbitrary choice: PASS.** There is no optimizer, solution, inverse discount or
  normalization selected with choice; all data and candidate vectors are arguments.

## Vacuity, junk values, readability and traps

For nonempty states take any beta, H=Q=F=0, u=0 and m=m0 a probability vector.
All clauses hold. On empty states normalization fails. For one state beta=0,
m=1, m0=-5, u=7 also satisfies the predicate; beta=-1, u=0 and m=m0=1 is another
accepted non-discounted instance. Both are honestly disclosed by the note.
Positive beta alone gives no uniqueness: with beta=1, m=m0=(1/2,1/2), Q=F=0,
H_1(p)=p_2/2 and H_2(p)=p_1/2, every u=(a,-a) solves the equations. This confirms
the note's example and its insistence on additional structural assumptions for
uniqueness. No claim of uniqueness is part of this definition.

There is no division by beta, so beta=0 is an algebraic degeneracy, not a junk
inverse. There are no integrals or derivatives. The equations and their restricted
model interpretation are readable. None of the compact-support, L-infinity-duality,
vector-target or L1-compactness traps applies. No theorem witnesses or constants
with prescribed dependencies are being asserted.

## Mechanical warnings and verification limits

Ran `python3 tools/mfg.py coherence` in this worktree, without `--write`.
It reported **no statement-specific warning for this target**, including no
argument-free Prop definition in its closure. Manual unfolding found no such
fixed claim either. The run exited 1 because `docs/ledger.csv` is out of date;
that is a repository-record failure, not a detected defect of this definition.
The five warnings were unrelated proved-but-open tasks for
FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reported 423 upstream declarations without notes. None of those messages
adds a hidden hypothesis to this target. The ledger and all other files were left
unchanged. No compilation, audit recording, approval or git write was performed;
the mathematical checks and examples above are source/code inspection and written
proof sketches, not claimed Lean-compiled witnesses.

## Comparison form check

Checked all six completed comparisons with the required absolute-path command:
`python3 'tools/mfg.py' audit-form`
followed by their six paths, from the auditing worktree. The checker requires the
words “section 7” or “section 14” rather than the section symbol in ruled rows;
the references were spelled out accordingly and the check was rerun.
