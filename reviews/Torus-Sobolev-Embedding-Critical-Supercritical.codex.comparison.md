# Fidelity comparison: Torus-Sobolev-Embedding-Critical-Supercritical

Auditor: codex. Date: 2026-12-04.

Source premises reconstructed before opening target Lean/challenge:
Brezis (2011), `literature/books/foundations/Brezis2011.pdf`, Corollary 9.11,
printed pp. 281-282, states W^{1,N}(R^N) embeds continuously into L^q(R^N)
for every N <= q < infinity; its bound C depends on q,N, never on u.
Theorem 9.12, p. 282, assumes p>N and yields L^infinity and Holder control
with exponent 1-N/p and C depending only on p,N. These are whole-space
statements, not statements on the torus. The Sobolev definition is distributional
with u and every weak partial derivative in L^p, 1<=p<=infinity (pp. 263-264).
For the unit torus the intended consequence is: for every d>=2, d<=p<=infinity,
and finite 1<=r<infinity there is a uniform C(d,p,r)>0 controlling every u's
L^r norm by its full W^{1,p} norm. The lower r values use finite measure;
periodic localization and a fixed cutoff give the whole-space estimates.
The critical endpoint r=infinity is false when p=d>=2; for p>d it is true.
No mean-zero assumption or smoothness restriction is intrinsic to this result.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| d : Nat | standing | Finite dimension of the Euclidean/periodic geometry. |
| hd : 2 <= d | ruled (plan.md, section 7, restricted statements) | Explicitly disclosed; d=1 is covered by a separate note and target. |
| p : ENNReal | source | Sobolev exponent, including infinity. |
| r : ENNReal | source | Target Lebesgue exponent. |
| Fact (1 <= p) | typing | Instance required by the graph norm; follows already from hd and hdp. |
| Fact.out : 1 <= p | typing | The instance's only proof field adds no independent premise. |
| hdp : d <= p | source | Critical or supercritical input exponent. |
| hr : 1 <= r | source | Banach Lebesgue target range. |
| hr_top : r != top | excess | Correct for the critical branch, but excludes the supercritical endpoint required by pending_decisions.md R15. |
| C : R, existential before u | source | Uniform embedding constant may depend on d,p,r, not u. |
| 0 < C | source | Positive finite constant. |
| u : Torus.W1p d p | ruled (pending_decisions.md, D1-D2; plan.md, section 14) | Periodic adaptation of the Sobolev space. |
| u.val : Ambient d p | typing | Subtype carrier of the weak-gradient graph. |
| u.val.1 : Lp R p (torusMeasure d) | ruled (pending_decisions.md, D1-D2) | Value is an actual Lp class, not an arbitrary function. |
| u.val.2 : Fin d -> Lp R p (torusMeasure d) | ruled (pending_decisions.md, D2) | All coordinate weak derivatives are Lp classes. |
| u.property : u.val in weakGradientGraph d p | ruled (pending_decisions.md, D2) | Weak-gradient compatibility, expanded below. |
| i : Fin d in graph constraints | typing | Every coordinate. |
| phi : SmoothPeriodic d in graph constraints | ruled (pending_decisions.md, D1-D2) | Every smooth periodic test, with fields listed below. |
| phi.toFun : EuclideanSpace R (Fin d) -> R | ruled (pending_decisions.md, D1) | Scalar test function. |
| phi.smooth : ContDiff R infinity phi.toFun | ruled (pending_decisions.md, D1) | Smoothness of tests, not of u. |
| phi.periodic : IsPeriodic phi.toFun | ruled (pending_decisions.md, D1) | Integer-periodic tests. |
| k : Fin d -> Int and x in phi.periodic | ruled (pending_decisions.md, D1) | Invariance under every lattice translation at every point. |
| graph equation: integral g_i phi + integral f partial_i phi = 0 | ruled (pending_decisions.md, D2) | Exactly the distributional derivative relation. |
| Integrable f and Integrable g_i in HasWeakDeriv characterization | typing | Consequences of Lp membership, p>=1 and probability measure; not extra assumptions. |
| normalized product Haar torusMeasure d | ruled (pending_decisions.md, D1) | Fixed measure of mass one, not a varying measure parameter. |

Source against note: the note correctly labels the result a project lemma and
explicitly discloses periodic localization, the dimensional split, and the
omitted infinity endpoint. Its bibliography key has 2010 in its name but the
canonical entry and local book are 2011, as the note says. Corollary 9.11 is
on pp. 281-282, and Theorem 9.12 is on p. 282. The whole-space critical result
has r>=d; the periodic setting permits 1<=r<d by probability-measure exponent
monotonicity. No source asserts that a nonzero periodic function belongs to
W1p(R^d) without localization. The note's cutoff explanation addresses that
necessary distinction.

However, the recorded decision `pending_decisions.md`, R15 (4 December 2026),
specifically requires the r=infinity case for p>d in this note and says it is
not to be left as a disclosed stepping stone. This is a relevant recorded
mathematical-scope decision, not an instruction taken from arbitrary source
text. The present target excludes infinity uniformly, and the note says a
separate endpoint theorem would be future work. That position does not meet
R15. Section 7's general permission for disclosed restrictions cannot override
this specific decision. The row hr_top is excess for the required supercritical
scope; it is necessary only if p=d is also allowed without a case distinction.

Note against Lean: `lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean:586`
and `Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean:71` agree. C is
chosen after d,p,r and before every u. Both genuine MemLp membership and the
extended-norm inequality are asserted. The finite norm of the graph prevents
an infinite right-hand side, and C>0 makes ofReal C its faithful embedding.
The real norm of u includes both its value and all derivatives; it is not a
homogeneous seminorm silently omitting constants. The linked space note
explicitly gives the maximum graph norm. It is equivalent to the book's sum
norm with dimension-dependent factors, which the allowed C absorbs.

Independent proof for the periodic generalization and the statement as written:
set s=max(r,d+1) and q=d*s/(d+s). Since d>=2 and s>=d+1, 1<=q<d, q<=p, and
q*=d*q/(d-q)=s>=r. On the probability torus, lower the integrability of the
value and each weak derivative from p to q with norm at most one. A fixed
smooth cutoff of the periodic lift gives the ordinary subcritical Sobolev
bound at exponent q*: the support occupies only finitely many unit cells,
and the product rule bounds its full W1q norm by a constant depending on d,q
times the periodic graph norm. Lower q* to r using mass one. Constants depend
only on d,p,r and the fixed cutoff, never u; the cutoff can be fixed in terms
of d. For p=infinity the reduction to finite q is still valid, so no false
smooth-density-in-W1infinity assertion is needed. This agrees with the actual
proof's exponent reduction. Alternatively the source critical/Morrey statements
apply after the same localization. For p>d, Morrey gives the additional
L-infinity bound demanded by R15.

Definition examination (closure of the target, not a separate approval of the
Codex-authored space note): `Spec/Sobolev/Torus.lean` defines Ambient as the
product Lp x (Fin d -> Lp); weakGradientGraph is precisely the intersection of
kernels of the weak-test functionals; W1p is that submodule's carrier; value is
the first continuous linear projection. Body PASS: there is no asserted
embedding theorem, extra regularity, mean-zero constraint or hidden bound in
the graph. Carrier PASS: actual Lp classes with all weak derivatives in Lp,
also when p=infinity. Representative independence PASS: pairings and norms
are invariant under a.e. equality. The canonical measurable torus section is
used only for smooth periodic tests; different integer translates have equal
test values and equal derivatives. Characterization PASS: periodic tests give
the usual distributional equations; local tests periodize, while partitions
of unity recover all global periodic tests. Weak derivatives are unique, so
the graph does not admit arbitrary independent gradients. In the implementation,
`Torus.mem_weakGradientGraph_iff` and `value_injective` explicitly verify these
properties. Arbitrary-choice check PASS: coercing an Lp class picks a representative,
but both MemLp and eLpNorm are a.e.-invariant; no pointwise claim depends on it.

Junk and known traps: tests and their derivatives are smooth periodic, hence
bounded on a fundamental cell. Their products with the Lp value/gradient are
integrable since p>=1 and the measure is finite. The pairing at p=infinity
uses L-infinity x L1 integration and does not identify the entire dual of
L-infinity with L1. No unrestricted L1 weak subsequence is extracted.
The finite-dimensional real coordinate gradient has its needed target
structure. Localization uses an actual compactly supported smooth cutoff on
R^d, not HasCompactSupport for a restricted measure. All fderiv evaluations
in test derivatives are guarded by smoothness. Denominators q formulas in the
proof are positive (q<d); no totalized zero division enters the target.

Vacuity and failure witness: d=2, p=3, r=infinity, u identically 1 on the unit
torus is a concrete legitimate supercritical case. Its graph norm and
L-infinity norm are both 1, and Morrey's estimate applies, but hr_top prevents
instantiating the current theorem at these parameters. This is a counterexample
to coverage of the specifically required endpoint, not to the finite-r theorem.
For finite r, the same nonzero constant demonstrates non-vacuity and forces
any embedding constant to be at least 1. There is no mathematical counterexample
to the existing implication; the independent proof above establishes it.
For comparison, at p=d>=2 a cutoff of log(log(1/|x|)) near zero is unbounded,
while its gradient has d-th power radial integral proportional to
integral dr/(r log(1/r)^d), which is finite. Periodizing it shows why the
critical branch must retain finite r even when the supercritical branch is
strengthened. Simply dropping hr_top without a replacement condition would
be false.

Mechanical check: `mfg.py coherence` emitted no warning specific to this target
or its closure, including no nullary Prop warning. The only failure was the
unrelated out-of-date built book, plus open-task warnings for five other paper
notes. No other comparison was read, and no build or audit record was changed.

Verdict: FAIL
The finite-r theorem is sound and its project-lemma explanation is otherwise
adequate, but its unconditional exclusion of r=infinity conflicts with the
explicit supercritical endpoint requirement in R15. The target needs a condition
allowing infinity when p>d while retaining finite r when p=d, with the required
specification-change record made by the author rather than by this audit.
