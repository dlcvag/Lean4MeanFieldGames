# Periodic-Convex-Uniform-Superlinearity — fidelity comparison (codex)

Source premises reconstructed before opening the note, its Lean, or its challenge:
`literature/books/Tran2021/chapter-periodic.tex:32,71-78,1023-1025` assumes H continuous, integer-periodic in y, uniformly coercive, and convex and superlinear in momentum separately for every y. The last quantifier is pointwise: its initial radius may depend on y. The optimal-control setting in `chapter2-HJ.tex:695-701` instead asks uniform superlinearity. The requested bridge is an unprinted project lemma: for every real slope K there should be a radius R depending on K and H, uniform over all y and all momenta of norm at least R. A compact-cell and convex-ray proof is necessary; simply assuming a uniform version would lose the intended result.

Verdict: PASS

The note explicitly labels this as an unprinted project lemma, with `project-lemma` in its metadata. Its claim connects exactly the pointwise premise of Theorem 4.16 to the uniform growth required by the control representation. The signature at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean:149` and its challenge in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean` preserve the essential order ∀K ∃R ∀y ∀p. In particular the radius is outside the spatial quantifier. Uniform coercivity is a chapter standing assumption, not a replacement for the desired conclusion.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous : Continuous (uncurry H)` | standing |
| `hH.periodic`, integer-shift invariance | source |
| `k : Fin n → ℤ` in periodicity | standing |
| `y : ℝⁿ` in periodicity | source |
| `p : ℝⁿ` in periodicity | source |
| `hH.coercive : ∀M ∃R ∀y p, R ≤ ‖p‖ → M ≤ H y p` | standing |
| `M : ℝ` in coercivity | standing |
| `R : ℝ` in coercivity | standing |
| `y` in coercivity | standing |
| `p` in coercivity | standing |
| `R ≤ ‖p‖` in coercivity | standing |
| `hconv : ∀y, ConvexOn ℝ univ (H y)` | source |
| `y` in `hconv` | source |
| `hsup : ∀y, Superlinear (H y)` | source |
| `y` in `hsup` | source |
| Momentum variable in the `Superlinear` limit | source |
| Universal slope `K : ℝ` in the conclusion | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Existential radius `R : ℝ` in the conclusion | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Universal spatial point `y` after that radius | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Universal momentum `p` after that radius | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Tail condition `R ≤ ‖p‖` in the conclusion | ruled (plan.md section 7, Restricted statements and project lemmas) |

The three named fields are the entire project bundle, as inspected in `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43`. It does not include uniform superlinearity, differentiability, or the theorem being proved.

Independent proof: bound |H(y,0)|≤B uniformly using continuity and the compact periodic cell. Given K, put A=max(K,0)+1. At each spatial point a choose r_a≥1 so large that H(a,q)−H(a,0)>A r_a for every ‖q‖=r_a. Pointwise superlinearity yields this strict margin. Compactness of that sphere and continuity make the same strict inequality hold for z in an open neighborhood U_a of a, uniformly over the sphere. Finitely many U_a cover the compact cell. For z in a chosen neighborhood and ρ=‖p‖≥r_a, convexity on the segment from 0 to p gives H(z,p)−H(z,0)>Aρ by applying the sphere estimate at (r_a/ρ)p. Thus H(z,p)>Aρ−B≥Kρ when ρ≥B. Taking a radius larger than 1, B and all the finitely many r_a, and translating any y into the cell, proves the claim. The construction works for negative as well as positive K. When n=0 choose R=1; no momentum meets the tail condition, exactly as norm-infinity growth on a bounded singleton requires.

Witness dependence: R may depend on H, K and n (including the finite cover and B), but never on the subsequently quantified y or p. The source does not provide a uniform rate in H or an explicit radius. The Lean imposes none. Allowing arbitrary real R rather than requiring R>0 is equivalent: replace it by max(R,1).

Definitions, separately checked:

- Body: PASS. `IsPeriodicCoerciveHamiltonian` is exactly joint continuity, period-one lattice invariance, and a uniform lower tail bound. `Superlinear` at `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean:40` means H(y,p)/‖p‖ tends to +∞ along norm-infinity for each fixed y.
- Carrier/type: PASS. Real Euclidean space has compact spheres and a compact fundamental cell; these are the geometry used in the proof.
- Representatives: PASS. Integer invariance is imposed for every integer vector, so reducing y to any representative gives the same H.
- Characterization: PASS. The conclusion is equivalent to uniform quotient growth after increasing R above zero. It does not merely give uniform coercivity, since K is an arbitrary coefficient of ‖p‖.
- Arbitrary choice/junk: PASS. The statement has no integral, conjugate conversion, chosen effective constant, or optimizer. Division in `Superlinear` is tested only at large norm. Choices of local radii in the proof produce an existential witness with the required property; they do not define a supposedly canonical mathematical object.

Vacuity test: H(y,p)=½‖p‖² is periodic, convex, continuous and superlinear, and for K>0 one may take R=2K. Nonconstant bounded periodic potentials may also be added. Removing periodicity can destroy uniformity: in dimension one, H(y,p)=p²/(1+y²)+|p| is continuous, convex, uniformly coercive and pointwise superlinear, but for K=2 and each large positive p choose y with 1+y²>p to get H(y,p)<2p. Thus even the bundle's uniform coercivity does not smuggle in the conclusion. No weak-convergence argument from L¹ boundedness, compact-support identification, or duality assertion occurs. The target is readable and proves the needed full uniform result, not a bounded-cell-only surrogate.

Mechanical check and scope: `mfg.py coherence` was run without `--write`. It exited 1 solely with `docs/ledger.csv is out of date`, and also noted 371 upstream declarations without notes. It printed no statement-specific warning, including no zero-argument Prop warning, for these targets. This is not a claim that the whole-project coherence gate passed. The relevant specification bodies were inspected directly; no hidden fixed proposition was found. No ledger regeneration, build, audit recording, approval, or Git write was performed. This is a source/statement audit, not a fresh kernel replay. The final comparison form was checked with `mfg.py audit-form`.

A whitespace-normalized text comparison of the complete target signatures against their challenges found exact matches for every target of this note (seven target signatures across the five notes). This confirms textual agreement; it is not a new compiled challenge check.
