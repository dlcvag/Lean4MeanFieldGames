# Fidelity comparison: Stationary-Fokker-Planck-Periodic-Integral-Positivity

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

Evans, literature/books/foundations/Evans2010.pdf, §6.4.2, Theorem 4, printed p. 350: on a bounded connected open set U, a C²(U)∩C(cl U) function for a uniformly elliptic operator L=-a^{ij}D_ij+b^iD_i+c with c≥0 satisfying Lu≥0 cannot attain a nonpositive interior minimum unless constant. Gilbarg–Trudinger, literature/books/foundations/GilbargTrudinger2001.pdf, Theorem 3.5, p. 35, explicitly permits unbounded domains and local ellipticity/boundedness. For the stationary Fokker–Planck consequence, expand εΔm-div(mb)=εΔm-b·Dm-(div b)m. If m≥0 and this expression is ≤0, replace (div b)/ε by its positive part, and apply the strong minimum principle at a zero. With ε>0, m C² and b C¹ locally, all coefficients are locally bounded. The zero set is relatively open and closed, so connectedness gives zero everywhere or positivity everywhere. This is a derived result, not the text of either printed theorem. GPV Proposition 4.3, p. 36, only preserves nonnegativity in a time-dependent equation and does not itself assert stationary strict positivity. For a continuous periodic nonzero nonnegative solution on all R^d, strict positivity on the compact closed unit cube gives a positive minimum c, which by periodicity bounds m everywhere. c may depend on the whole solution; no data-uniform estimate is claimed. Positive cell mass implies nontriviality, because the zero function has zero integral.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; arbitrary finite spatial dimension | standing |
| ε : ℝ; arbitrary diffusion coefficient | ruled (plan.md section 7, project lemmas; proof sketch below) |
| hε : 0 < ε; strict ellipticity | source |
| m : R^d → ℝ; density being tested | ruled (plan.md section 7, project lemmas; proof sketch below) |
| b : R^d → R^d; drift | ruled (plan.md section 7, project lemmas; proof sketch below) |
| hm : m is C², on U in the supersolution version | source |
| hb : b is C¹, on U in the supersolution version | ruled (plan.md section 7, project lemmas; proof sketch below) |
| hm_nonneg : ∀ x (in U), 0 ≤ m x | source |
| hpde : ∀ x (in U), ε Δm − div(bm) = 0 | ruled (plan.md section 7, project lemmas; proof sketch below) |
| hm_per : IsPeriodic m; every lattice translate has the same value | ruled (plan.md section 7, project lemmas; proof sketch below) |
| IsPeriodic.k : Fin d → ℤ; every integer vector | standing |
| IsPeriodic.x : R^d; every base point | standing |
| hint : 0 < ∫_Q m; positive cell mass | ruled (plan.md section 7, project lemmas; proof sketch below) |
| euclideanCell defining i : Fin d; 0 < x_i ≤ 1 | standing |
| x : R^d in the PDE, sign and conclusion; all points in the indicated domain | source |
| i : Fin d in the Laplacian and divergence sums | typing |
| δ : ℝ; existential lower bound chosen after the entire solution | ruled (plan.md section 7, project lemmas; proof sketch below) |
| 0 < δ and ∀ x, δ ≤ m x | ruled (plan.md section 7, project lemmas; proof sketch below) |

## Source against note; note against Lean

The note explicitly identifies this as a library corollary, not Evans's printed theorem or GPV's time-dependent Proposition 4.3. The Statement matches `lean/PDEBase/FokkerPlanck/StationaryPositivity.lean:291` and the corresponding target in `Challenges/PDEBase/FokkerPlanck/StationaryPositivity.lean`. The source operator's sign convention is accounted for: the nonnegative zero-order coefficient belongs to **minus** the normalized Fokker–Planck operator. There is no hidden assumption on the sign of div b. “Viscosity” here denotes the positive diffusion coefficient; it does not mean a nonsmooth viscosity solution.

The explicitly disclosed whole-space/local and periodic specializations are permitted project consequences under plan.md section 7. The front matter lacks that section's `project-lemma` tag; this is a metadata correction to make when maintaining the note, distinct from the mathematical fidelity judgment here.

## Independent proof and constants

At a zero of m, expand the divergence and set β=−b/ε and c=max(div b/ε,0). Since m≥0, Δm+β·Dm≤cm. On a ball compactly contained in the open domain, β,c are bounded and c≥0. Evans's minimum principle shows m vanishes throughout that ball. Its zero set is relatively closed by continuity and relatively open by this argument. Preconnectedness forces it to be the whole domain if nonempty. This proves the unbounded-domain extension without a boundary regularity premise. For d=0 the space is a singleton and the dichotomy follows directly from nonnegativity; on an empty domain both universal alternatives hold.

Nontriviality rules out the zero alternative. The continuous function m attains its minimum on [0,1]^d; strict positivity makes that minimum δ positive, and integer translation carries the bound to every point. Only m, not b, needs to be periodic. δ is chosen after m,b,ε,d and can depend on the whole density; no uniform constant depending only on coefficient bounds or mass is claimed. Indeed m≡a with a→0 proves that no positive bound independent of the solution could hold without normalization.

Positive cell integral implies m is not identically zero. C² regularity gives continuity on the closed cell, hence integrability on Q=(0,1]^d. At d=0, Q is a point of volume one, and its integral is m at that point.

## Definitions, vacuity, junk and traps

`partialDeriv i f x` in `lean/AnalysisBase/Spec/Domains/Torus.lean:31` is the Fréchet derivative evaluated at the ith unit vector. C² regularity of m and C¹ regularity of b on an **open** domain make both the second derivatives and the product derivatives genuine. No value outside the open domain affects them. The operator is the classical scalar Laplacian and full product divergence, not merely b·Dm. `IsPeriodic` quantifies over every integer vector; it is a predicate, not a structure containing additional hypotheses. `euclideanCell` uses coordinate inequalities, not the order interval of some unrelated norm. There are no other project bundles in the signature.

Nonvacuity: m≡0 and b≡0 realize the zero alternative; m≡1 and b≡0 realize positivity and, when required, positive mass and a uniform bound. A nonconstant periodic example is any positive smooth periodic m with b=ε∇log m: then bm=ε∇m and the PDE holds. No junk derivative, nonintegrable integral or division by zero is used. There is no compact-support density assertion, duality identification, infinite-dimensional vector target or weak L¹ compactness claim. The assumptions and conclusion have their ordinary mathematical meaning, and the stated corollary is the actual target.

## Mechanical checks and scope

`mfg.py coherence` completed with two project-wide failures: the built book edition and built status edition are out of date. It also reported 475 upstream declarations without notes. It emitted no statement-specific zero-argument Prop warning for this target. No generated book, record or source was changed. The audit is a source and statement inspection, not a fresh compilation or kernel replay. No other auditor's comparison was read.


Verdict: PASS — the disclosed stationary corollary and its hypotheses match Lean; the local minimum-principle and compactness arguments justify the source specialization.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
