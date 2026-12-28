# Fidelity audit: Filtered-Brownian-Motion-Multidim

## Source premises reconstructed before reading the note or Lean

Source: Øksendal, *Stochastic Differential Equations*, sixth edition,
`literature/books/foundations/Oksendal2003.pdf`, bibliography key `MR2001996`
(checked in `bibliography/mfgv10_nn.bib`). The source works on a probability
space (Ω, F, P), with nonnegative real time and real or finite-dimensional
Euclidean random variables. Section 2.2, Definition 2.2.1, pp. 12–15, specifies
Brownian finite-dimensional laws; a continuous version can be chosen.
Definition 3.1.3, p. 25, defines adaptedness relative to an increasing family
of sub-σ-algebras. The natural Brownian filtration includes null sets.
Section 3.3, pp. 34–35, permits a larger filtration H provided B remains
an H-martingale; integrands must be adapted to this same H.

Section 3.3, p. 34, (ii)′ and Definition 3.3.1, and Section 5.3, p. 74: H_t is increasing, B is a finite-dimensional Brownian motion adapted to H and a martingale relative to it. In the continuous setting the whole vector B_t−B_s is independent of H_s for every s ≤ t and has centered Gaussian law with covariance (t−s)I. Independence of each coordinate from H_s separately would not suffice for vector independence. Section 2.2 gives the joint finite-dimensional laws before selecting a continuous version. Each noise coordinate must share the same filtration; arbitrary extra information is allowed only if it preserves the Brownian property.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`
extends the full project bundle `IsPreBrownianMotion B 0 P`, not a list of
unrelated scalar motions. At
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` that parent has
both `isPreBrownianReal_coord` and `iIndepFun_coord`. The latter concerns
random paths, so all finite collections of coordinate/time evaluations have
the correct joint independence. `indep_sub` then asks independence of the
whole vector increment from H_s. The constructor and three requested
projections preserve exactly these data.

Source (2.2.15), p. 15, supplies independent coordinate processes;
Section 3.3, p. 34, supplies the common filtration example; Section 4.2,
pp. 48–49, uses the resulting matrix Brownian motion. Decision ST1 in
`docs/STOCHASTIC_PLAN.md:13` explicitly adopts the coordinate encoding.
The note states the absence of path continuity and the arbitrary-filtration
scope. Its warning about repeated coordinates is pertinent: B_2=B_1 is
rejected by the parent independence field in positive dimension.


## Binder and hypothesis inventory

The table covers the definition, `.mk`, and every requested projection.
Implicit parameters are the same in each declaration. Project-defined parent
structures are expanded rather than treated as opaque assumptions.

| Binder or hypothesis | Classification | Meaning or justification |
|---|---|---|
| `Ω : Type*` | source | The sample space; the universe level is only typing. |
| `mΩ : MeasurableSpace Ω` | source | Ambient σ-algebra F. |
| `P : Measure Ω` | standing | Probability follows from the fields, rather than a separate instance argument. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md, section 14) | An explicit filtration, not necessarily completed or natural; proof sketch below. |
| `ℱ.seq` | source | A σ-algebra H_t for each t. |
| `ℱ.mono'` | source | H_s ⊆ H_t whenever s≤t. |
| `ℱ.le'` | source | Each H_t is a sub-σ-algebra of F. |
| `m : ℕ` | source | Finite noise dimension; zero dimension is checked below. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)` | source | An m-dimensional real process. |
| `toIsPreBrownianMotion` in `.mk` and the inherited field | ruled (decision ST1, docs/STOCHASTIC_PLAN.md:13) | The selected coordinate encoding of Brownian laws. |
| Parent `isPreBrownianReal_coord` | source | Every coordinate B_i−0 has scalar Brownian finite-dimensional laws. |
| Coordinate binder `i : Fin m` | source | Every coordinate. |
| Fixed start vector `x=0` | standing | Chapters 3–4 use Brownian motion starting at zero. |
| Scalar parent `hasLaw` for each coordinate | source | For every finite time set I the coordinate evaluation vector has its Brownian projective law. |
| Finite-time binder `I : Finset ℝ≥0` | source | Every finite collection of times. |
| `HasLaw` a.e. measurability and pushforward equality | source | The exact centered Gaussian law with Brownian covariance. |
| Parent `iIndepFun_coord` | source | Independence of the entire coordinate random paths, (2.2.15). |
| Random-path evaluation binders ω and t | typing | ω ↦ (t ↦ B_t(ω)_i), with the product σ-algebra on real paths. |
| `adapted : Adapted ℱ B` | source | For every t, the vector B_t is H_t-measurable. |
| Time binder t in `Adapted` | source | Every nonnegative time. |
| `indep_sub` field | ruled (plan.md, section 14) | Entire vector increment independent of arbitrary supplied past H_s; proof sketch below. |
| `s : ℝ≥0` in `indep_sub` | source | Past time. |
| `t : ℝ≥0` in `indep_sub` | source | Future time. |
| `s ≤ t` in `indep_sub` | source | Nonnegative increment length. |
| Sample variable ω in the increment comap | typing | The vector-valued increment function. |
| Borel measurable-space instance for EuclideanSpace in comap | typing | Usual finite-dimensional Borel sets. |
| `self` in the three requested projections | typing | A proof of the complete bundle, including both parent fields. |

## Definition and projection checks

- **Body: PASS.** Includes all scalar laws, independence of coordinate paths,
  vector adaptedness and independence of the vector increment from H_s.
- **Carrier/type: PASS.** Finite-dimensional real Euclidean target, with no
  missing Banach-space assumptions. State and noise are not conflated here.
- **Representative independence: PASS.** Raw processes are used, not chosen
  path representatives. Fixed-time modifications preserve the laws and
  independence; exact adaptedness is a separate condition on the chosen
  process when the filtration is not completed.
- **Characterization: PASS.** Independent scalar Gaussian Brownian processes
  yield the finite-dimensional vector law with covariance
  δ_ij min(s,t). Conversely that joint Gaussian law gives the independent
  scalar coordinate processes, by cylinder events and a π–λ argument.
  This is full vector Brownian law, not merely correct marginals.
- **Arbitrary choice/junk: PASS.** No integral, division, norm fallback or
  `Classical.choose` appears in this definition or its parent.

For the section-14 filtration generalization, factor the Gaussian laws of
finite disjoint vector increments, then extend independence from past
cylinders to the generated past σ-algebra. Completion preserves the identities.
For an arbitrary supplied H satisfying the fields, every coordinate increment
is integrable and has conditional mean zero, so B is an H-martingale.
For a continuous Brownian H-martingale the matrix of quadratic covariations
is tI. Applied to each θ·B, the exponential-martingale argument yields
E[exp(i⟨θ,B_t−B_s⟩)|H_s]=exp(−‖θ‖²(t−s)/2), hence independence of the
whole vector. Thus the source's continuous setting and the explicit increment
condition agree mathematically. No completed filtration is needed merely to
state this interface, and it serves the source's common-history component
integrals. This is a proof sketch of the interpretation, not a claim that the
repository has formalized Lévy's characterization.

There is a subtle zero-dimensional check: when m=0, the scalar-coordinate
field is empty, but `iIndepFun_coord` is **not** vacuous about total mass.
Mathlib's `iIndepSets` tests every finite subset, including the empty subset;
its empty intersection/product identity is P(Ω)=1. This is visible in
`Mathlib/Probability/Independence/Kernel/Indep.lean:68` and its
`iIndepSets.ae_isProbabilityMeasure` lemma. Consequently P=0 is excluded
even for m=0. For m>0 the scalar `HasLaw` field also forces probability.
At m=1 the definitions reduce to the scalar version. At s=t independence
of the zero vector is automatic on a probability space.

Independent Wiener coordinates, with their joint natural filtration, witness
all fields for every positive m. The unique zero-dimensional process on a
probability space handles m=0. The proposed tuple (W,W) fails the independent
path requirement: an event such as {W_1>0} would have to be independent of
itself despite probability 1/2. Revealing a future vector increment in H_0
also fails the increment field. These tests rule out two common weak encodings.

The requested parent projection returns both parent fields. The adaptedness
and independence projections return the corresponding fields, with the same
s≤t binder; `.mk` requires them all. They introduce no constants or witnesses
and assert no existence theorem. The note's phrase about the rule
`dB_i dB_j=0` should be understood in the source's continuous setting: the
parent independence supplies zero cross-covariance, while vector independence
from H_s supplies the filtration-relative property. The structure does not
claim a quadratic-variation theorem for arbitrary path versions.

The known support, L∞-duality and L¹-compactness traps do not occur. The
finite-dimensional target and the two different independence requirements
were checked explicitly, as was the empty-index boundary.

## Mechanical checks and audit scope

I compared the exported signatures of all five requested declarations with
the structure source. The exact `coherence.disguised_theorems` routine used by
`mfg.py coherence`, applied to their existing exported closures, returned no
zero-argument Prop warnings. `coherence.unclosed_tasks`, applied to the
existing ledger, likewise returned none. I used these read-only warning
routines rather than triggering `coherence`'s automatic export rebuild and
record reads. I did not read other comparison files, record an audit or run a
new build. This audit checks statements, not implementation status of the
existence or natural-filtration results mentioned in the note. The form check
is `mfg.py audit-form`.

Verdict: PASS
The vector definition retains joint Brownian laws and full-past increment
independence, including the probability normalization in zero dimension.
