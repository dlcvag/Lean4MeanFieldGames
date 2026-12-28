# Fidelity audit by codex

## Source premises reconstructed before opening Lean

Audit scope: this definition only, with no challenge. No other system's comparison was read.
Citation discovery exposed excerpts of the notes before this source reconstruction; the full
notes and all Lean definitions were opened only after the reconstruction below was written.
Sources were checked in `literature/`
(the auditing worktree has no `literature/` directory). Bibliography keys were checked against
`bibliography/mfgv10_nn.bib`.

Gomes, Mohr and Souza (2010), `papers/GomesMohrSouza2010/JMPA-2010-published.pdf`,
§1, Definitions 1–2, pp. 309–310, equation (1), and §2, Assumption 7, p. 312:
fix natural numbers d > 1 and N >= 1, pi0 in the probability simplex S, terminal
vector V^N in R^d, and costs c_ij(pi,P). P is a stochastic matrix, with every row
nonnegative and summing to one. For each pi,V, Definition 2 supposes a Nash minimizer
exists. Nash minimization means that for every state i and every alternative row q
in S, replacing row i of P by q while keeping the other rows fixed cannot lower
sum_j [c_ij(pi,P)+V_j] P_ij. A solution has vectors (pi^n,V^n), 0 <= n <= N,
with prescribed initial/terminal data, and for each n < N some Nash minimizer P^n
with V_i^n=sum_j[c_ij(pi^n,P^n)+V_j^{n+1}]P_ij^n and
pi_j^{n+1}=sum_i pi_i^n P_ij^n. The later uniqueness assumption is not part of
Definition 2. Assumption 7 restricts costs to depend on P only through row i;
then the row choices decouple and the Nash condition is exactly individual row
minimization. The source costs are time independent and the terminal cost is a
fixed vector; neither time-dependent costs nor distribution-dependent terminal data
are printed in this definition. State count and horizon are strictly bounded below.

## Verdict and scope

Verdict: PASS

The own-row restriction is named in the title, written in the Statement and contrasted
with the general source in Fidelity. The predicate exactly characterizes the stated
Bellman/forward equations with a supplied optimal kernel. It does not certify a
probability-valued game for arbitrary initial vectors, nor claim the source's general
whole-matrix Nash model. Those limits are explicit.

## Binder and hypothesis table

No project structure hides assumptions. `IsMarkovKernel` and `ProbSimplex` are predicates;
all their clauses, including row normalization and nonnegativity, are listed below.
Plan.md section 7 permits explicitly named restricted cases; section 14 permits the concrete
extensions checked algebraically below.

| Binder or hypothesis | Classification |
| --- | --- |
| `ι : Type*`, arbitrary finite labels including fewer than two states | ruled (plan.md section 14, explicit finite-state equation extension) |
| `[Fintype ι]` | typing |
| `N : ℕ`, including zero | ruled (plan.md section 14, explicit zero-horizon extension) |
| `c : ℕ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, expected own-row cost with time dependence | ruled (plan.md section 7 restricted cases; section 14 time-dependent equation extension) |
| `m₀ : ι → ℝ`, not bundled with simplex membership | ruled (plan.md section 14, explicit unrestricted initial-vector extension) |
| `uN : (ι → ℝ) → ι → ℝ`, population-dependent terminal cost | ruled (plan.md section 14, concrete terminal-data extension) |
| `u : ℕ → ι → ℝ`, global value sequence | ruled (plan.md section 14, extension outside the horizon) |
| `m : ℕ → ι → ℝ`, global vector sequence | ruled (plan.md section 14, extension outside the horizon and unbundled probability) |
| `P : ℕ → ι → ι → ℝ`, supplied witness kernels | source |
| `m 0 = m₀` | source |
| `u N = uN (m N)` | ruled (plan.md section 14, population-dependent terminal-data extension) |
| Kernel time binder `k : ℕ` | source |
| Kernel time bound `k < N` | source |
| `IsMarkovKernel (P k)` | source |
| Kernel row binder `i : ι` and clause `P k i ∈ ProbSimplex ι` | source |
| Simplex element binder `r : ι → ℝ` used in its set predicate | source |
| Simplex coordinate binder `j : ι` | source |
| Simplex clause `∀ j, 0 ≤ r j` (for every chosen row and competitor) | source |
| Simplex summation binder `j : ι` | source |
| Simplex clause `∑ j, r j = 1` (for every chosen row and competitor) | source |
| Bellman time binder `k : ℕ` | source |
| Bellman time bound `k < N` | source |
| Bellman state binder `i : ι` | source |
| Bellman equality `u k i = c k i (P k i) (m k) + ∑ j, P k i j * u (k+1) j` | source |
| Bellman summation binder `j : ι` | source |
| Competitor binder `p : ι → ℝ` | source |
| Competitor hypothesis `p ∈ ProbSimplex ι` | source |
| Optimality inequality against this `p` | source |
| Competitor continuation-value summation binder `j : ι` | source |
| Forward time binder `k : ℕ` | source |
| Forward time bound `k < N` | source |
| Forward destination binder `j : ι` | source |
| Forward departure summation binder `i : ι` | source |
| Forward clause `m (k+1) j = ∑ i, m k i * P k i j` | source |
| Helper `ProbSimplex` carrier `ι` and `IsMarkovKernel` carrier `ι` | source |
| Helper finite enumeration instances | typing |
| Helper `IsMarkovKernel` matrix argument | source |

## Source against note; note against Lean

Definitions 1–2 and equation (1) were read on pp. 309–310; the row-local restriction
was verified at Assumption 7, p. 312, not assumed to be part of every game. The table
includes the source's chosen stochastic matrix, represented as an explicit argument
P rather than an existential hidden in a pair (m,u). Existence of such an argument
recovers the source's existential formulation on the stated subclass. The source's
global assumption that a Nash minimizer exists for every pi,V is not asserted by
this predicate: it only checks the supplied kernels at the evaluated data.

`lean/MFG/Spec/FiniteState/Basic.lean:163` agrees with the note clause by clause.
It uses `< N`, continuation step `k+1`, terminal time N, and **all** simplex competitors.
The equality ensures that the chosen row attains the cost, and the inequality makes
it a minimizer; it is not just an unattained infimum. The row-stochastic condition
is inside the predicate, not merely a docstring. The forward equation uses departure
i and destination j, as in the paper.

Proof sketch for the restriction and generalizations: set
c(k,i,p,pi)=sum_j c_ij(pi,p)p_j in the time-independent source case. Under Assumption 7,
row replacement changes the i-cost only through p, so the universal Lean inequality
is precisely the Nash row inequality after substituting the Bellman equality. The
converse follows by setting u_i to the chosen row's expected cost. For m0 in the
simplex, induction gives m_j(k+1)>=0 from products of nonnegative numbers, and
sum_j m_j(k+1)=sum_i m_i(k) sum_j P_ij(k)=1; thus all m(k), k<=N, are probabilities.
Index relabeling preserves each sum. Values beyond N are never read. Allowing time
as a cost parameter and terminal feedback uN(m(N)) still yields exactly the displayed
optimality and flow equations. A fixed source terminal vector is the constant
function uN. The proof checks the generalized **equation definition**, not a new
general existence theorem. The own-row uniqueness use is identified in Why it matters.

## Definition checks, separately

- **Body: PASS.** Both minimizer clauses, stochasticity, transport and endpoints are present.
- **Carrier/type: PASS for the named equation system.** General finite types, N=0,
  arbitrary initial vectors, time-varying costs and terminal feedback are disclosed.
- **Representatives: PASS.** All inputs are ordinary functions and finite vectors;
  no quotient, hidden chosen representative or almost-everywhere equality is involved.
  Only sequence values within the specified horizon affect the predicate.
- **Characterization: PASS for own-row equations.** The equality plus all-competitor
  inequality is necessary and sufficient for attained row optimality. It does not
  characterize source games with costs depending on other rows, as Fidelity explains.
- **Arbitrary choice: PASS.** P is supplied, not chosen by `Classical.choose`; several
  optimizers can give different valid triples. No uniqueness of P is smuggled in.

## Vacuity, junk values, readability and weak targets

Take two states, N=1, zero costs/value/terminal data, P the identity at every step,
and m constant equal to (1/2,1/2). All clauses hold and all row competitors tie.
Changing m to (-1,2) or (0,0) still satisfies every clause, verifying the note's
warning that simplex initial data must be imposed externally. These are not claimed
to be probability distributions. N=0 removes every step condition; only the two
endpoints remain. On the empty state type all coordinate/kernel conditions are
vacuous. This is a disclosed carrier extension, not existence of a population on
an empty state space. For N>0 and nonempty states, kernel normalization prevents
vacuous or empty row optimization. A cost depending on another row, e.g. c_1j=P_21
in two states, cannot be recovered from a single own-row argument; this explains
why the restriction must remain in the title.

No derivative, integral, supremum, division, or zero fallback occurs. Finite-dimensional
vectors and sums are readable and serve the discrete-time uniqueness system. No
uniform constants or theorem witnesses are asserted. The known compact-support,
L-infinity-duality, vector-target and L1-compactness traps do not arise. The audit
passes the displayed definition, not source coverage for its general Nash model.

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
