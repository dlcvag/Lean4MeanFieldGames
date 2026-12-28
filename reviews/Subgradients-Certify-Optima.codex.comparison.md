# Fidelity comparison: Subgradients-Certify-Optima

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

EkelandTemam1999 Chapter III §4, Proposition 4.1 and Remark 4.2, pp. 59–61: for the pair F(u)+G(Λu) and −F*(Λ*p*)−G*(−p*), the extremality relations Λ*p*∈∂F(u), −p*∈∂G(Λu) certify primal and dual optimality with equal values. With y=−p*, these are −Λ*y∈∂F(u), y∈∂G(Λu). Variables u,p* are arbitrary candidates subject to those relations, which entail finite function values at the contact points. No qualification is needed for this sufficiency direction. Supporting inequalities imply optimality and the Fenchel equalities imply zero duality gap.

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E : Type* | typing | Carrier for the stated real normed space. |
| [NormedAddCommGroup E] | standing | Source normed-vector-space setting; its topology is the norm topology. |
| [NormedSpace ℝ E] | standing | Real linear structure and continuous real dual. |
| F : Type* | typing | Carrier for the stated real normed space. |
| [NormedAddCommGroup F] | standing | Source normed-vector-space setting; its topology is the norm topology. |
| [NormedSpace ℝ F] | standing | Real linear structure and continuous real dual. |
| f : E → EReal | source | First objective, not assumed convex. |
| g : F → EReal | source | Second objective. |
| hf : IsProper f | standing | Proper extended-real function convention. |
| hf.1: ∀ z, f z ≠ ⊥ | standing | No value −∞; z ranges over the entire domain carrier. |
| hf.2: ∃ z, f z ≠ ⊤ | source | A finite point exists; z is existential and may differ between functions. |
| hg : IsProper g | standing | Proper extended-real function convention. |
| hg.1: ∀ z, g z ≠ ⊥ | standing | No value −∞; z ranges over the entire domain carrier. |
| hg.2: ∃ z, g z ≠ ⊤ | source | A finite point exists; z is existential and may differ between functions. |
| A : E →L[ℝ] F | source | Continuous linear coupling. |
| x : E | source | Candidate primal optimizer. |
| q : StrongDual ℝ F | source | Candidate dual optimizer, with source sign changed. |
| hfx : −q.comp A ∈ subdifferential f x | source | First support/extremality condition. |
| hfx nonbottom contact clause | source | f(x) is not −∞. |
| hfx nontop contact clause | source | f(x) is not +∞. |
| hfx support clause for every z∈E | source | f(x)−q(A(z−x)) ≤ f(z). |
| hgx : q ∈ subdifferential g (A x) | source | Second support/extremality condition. |
| hgx nonbottom contact clause | source | g(Ax) is not −∞. |
| hgx nontop contact clause | source | g(Ax) is not +∞. |
| hgx support clause for every y∈F | source | g(Ax)+q(y−Ax) ≤ g(y). |
| z, universal primal competitor | source | Global minimization over every primal point. |
| q′, universal dual competitor | source | Global maximization over every continuous dual point. |
| indices z and q′ in infimum/supremum | source | All primal and dual points; equality of optimal values. |

## Source comparison

Ekeland–Témam III Proposition 4.1, equations (4.10)–(4.11), and Remark 4.2, equations (4.22)–(4.25), printed pp. 59–61, supply the exact optimality relations. Definition I.5.1 and equation (5.2), pp. 20–21, do not require convexity of the function to define a global supporting subgradient. The sufficiency direction therefore needs neither convexity nor a qualification. The note is right about that; no family of local subgradients is being substituted for global supports.

After p*=−q, the source relations are −A*q∈∂f(x), q∈∂g(Ax), exactly Lean's `-(q.comp A)` and `q`. The two universal inequalities and equality of infimum/supremum are precisely the three claimed conclusions. Properness and membership supply finite values at x and Ax without an extra global finite-objective hypothesis. Production and challenge agree.

## Independent proof and dependencies

Add the two supporting inequalities at z and Az. The linear terms −q(A(z−x)) and q(Az−Ax) cancel, proving primal minimality. The first contact equality gives f*(−A*q)=−q(Ax)−f(x), and the second gives g*(q)=q(Ax)−g(Ax); these are finite. Negating and adding gives D(q)=f(x)+g(Ax). Fenchel's inequalities give D(q′)≤f(x)+g(Ax) for every q′, hence dual maximality and equality of optimal values. This proof uses no convexity, completeness, qualification, or differentiability.

There is no existential output: the input x and q themselves are certified. The equality of infimum and supremum, together with each attained extremum, entails equality of those two attained values even though Lean lists it through the extrema. Thus the target does not leave a hidden duality gap.
## Definitions and extended-real checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. Body verdict: PASS for `IsProper` (never −∞ and finite somewhere), `subdifferential` (finite contact value plus every global supporting inequality), and `conjugate` (supremum over every point of the continuous-dual pairing minus the function). Carrier verdict: PASS, EReal preserves infinities and StrongDual is the continuous real dual, not an algebraic dual. Representative-independence verdict: PASS, these are pointwise functions and sets with no quotient representatives. Characterization verdict: PASS: the supporting inequalities are precisely Ekeland–Témam Definition I.5.1 and equation (5.2), checked on printed pp. 20–21. Arbitrary-choice verdict: PASS: supremum/infimum denote unique order values; `noncomputable` is not a default-zero selector.

For convexity, `ConvexOn` includes convexity of the domain itself. Properness and the guard f(x)<⊤ make every evaluated `toReal` an actual finite value. A conjugate of a proper function cannot be −∞, since evaluating at a finite point bounds it below by a real number. Thus dual expressions never involve subtraction of two +∞ conjugates from each other: they are sums of negatives of conjugates, hence either finite or −∞. In a continuity qualification, EReal continuity at a finite value yields a neighborhood with finite real values, so it is the usual continuity condition. No theorem is smuggled into an argument-free Prop.

## Non-vacuity and strength

Take f=g=0, A any continuous linear map, and q=0; every x satisfies the premises. A nonconvex example is f(t)=(t²−1)², g=0 on ℝ, with x=1 and q=0: the zero supporting functional is valid at a global minimum, showing convexity was not tacitly required. The result genuinely certifies global extrema and equality; it does not assume their desired conclusion. There are no integrals, differential fallbacks, L∞ dual identifications, weak L¹ compactness, or test-support issues.

## Mechanical check and audit limits

`python3 tools/mfg.py coherence` printed no warning for this note, its target, or a nullary Prop in its closure. Its exit status 1 concerned the stale generated book and ledger; its three task warnings concern GPSM15/GPSM16. Neither was rewritten. I inspected the actual production signature and independent challenge, which are identical after whitespace normalization. This comparison does not claim a new compilation or kernel replay. No other panel comparison or seeded fixture was read, and no audit record was written.

Verdict: PASS
The source extremality conditions have the correct signs, finite contact values are enforced by the subdifferential definition, and the full global optimality conclusions follow without hidden regularity.
