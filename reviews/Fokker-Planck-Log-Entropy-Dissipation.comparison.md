# Fidelity comparison — Fokker-Planck-Log-Entropy-Dissipation

Auditor: codex (OpenAI), 2026-11-24.

## Source reconstruction (written before reading the note body, Lean or challenge)

Citation checked: `GPV` in `bibliography/mfgv10_nn.bib` is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The local source is `literature/books/GomesPimentelVoskanyan2016.pdf`. Chapter 4, pp. 35–37, sets the spatial domain to the standard unit torus R^d/Z^d with its unit-volume Lebesgue measure. Time is [0,T]; b(x,t) is a smooth periodic vector field and m is a smooth solution of m_t + div(bm) = Δm, with m(x,0)=m₀(x). The chapter initially assumes smooth nonnegative probability initial density, and (except when proving positivity) positive smooth solutions. All spatial and temporal variables are universally quantified on this cylinder.

Source: Proposition 4.5, pp. 36–37, formulas (4.7)–(4.9). For every smooth positive solution there are positive numerical constants C,c giving, at every admissible time, (∫1/m)′ ≤ C∫|b|²/m − c∫|Dm|²/m³, (∫log m)′ ≥ −C∫|b|² + c∫|D log m|², and (∫m log m)′ ≤ ∫|b||Dm| − ∫|Dm|²/m. The proof by weighted Cauchy yields numerical constants independent of the individual m,b,T or dimension; it does not assume these inequalities. The printed proof names φ(z)=1/z² and φ(z)=1/z for its first two substitutions, but the displayed identities require φ(z)=1/z and φ(z)=log z. This is a source proof misprint, not a premise. Positivity on the compact cylinder removes all denominators' singularities.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `C : ℝ` | source | The constant in (4.7)–(4.8), witnessed universally by C=1. |
| `0 < C` | source | Strictly positive multiplicative coefficient. |
| `c : ℝ` | source | The dissipation coefficient, witnessed universally by c=1/2. |
| `0 < c` | source | Strictly positive dissipation coefficient. |
| `d : ℕ` (including zero) | ruled | plan.md section 14: explicit Euclidean/periodic setting; the zero-dimensional case is checked below. |
| `T : ℝ` | standing | Chapter 4 fixes the time horizon. |
| `hT : 0 < T` | standing | A genuine positive time interval; it also gives unique one-sided derivatives at its ends. |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | standing | Scalar density; total extension away from the cylinder carries no hypothesis or conclusion. |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | standing | The smooth finite-dimensional drift from (4.2). |
| `hm`: joint `ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14, concrete calculus with the hypotheses the argument needs; weakening of the source C∞ hypothesis justified by the proof sketch below. |
| `hmx`: every `t ∈ Icc 0 T` has `ContDiff ℝ 2 (m(·,t))` | ruled | plan.md section 14; two spatial derivatives suffice, as checked below. |
| `hm_per`: every time slice of m is `IsPeriodic` | standing | m is a function on R^d/Z^d. |
| Positive-density premise `∀ x, ∀ t ∈ Icc 0 T, 0<m(x,t)` | source | Explicit in Proposition 4.5. |
| `hb`: joint `ContDiffOn ℝ 1 b (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14; only first drift derivatives enter the proof. |
| `hb_per`: every time slice of b is `IsPeriodic` | standing | The drift is defined on the torus. |
| `hpde`: `∀ x, ∀ t ∈ Icc 0 T`, the coordinate FP identity | source | Exactly (4.2), with the drift sign and diffusion coefficient one unchanged. |
| `x : EuclideanSpace ℝ (Fin d)` in all pointwise assumptions | source | Universal quantification over spatial points, including periodic lifts. |
| `t : ℝ` in assumptions and conclusions | source | Universal time quantification. |
| Membership `t ∈ Icc 0 T` | source | Full closed time interval of the source cylinder. |
| `i : Fin d` in all coordinate sums and partial derivatives | typing | Finite-coordinate representation of divergence, gradient and Laplacian. |
| `s : ℝ` in derivative and entropy-functional lambdas | typing | Bound time argument; it adds no mathematical hypothesis. |
| `y : EuclideanSpace ℝ (Fin d)` in spatial derivative lambdas | typing | Bound spatial derivative argument; it adds no mathematical hypothesis. |
| `IsPeriodic`: `k : Fin d → ℤ` | standing | Invariance under every lattice translation. |
| `IsPeriodic`: evaluation point `x` | standing | Periodicity at every spatial point, not merely an existence property. |
| `IsPeriodic`: implicit dimension `d : ℕ` | typing | The dimension already supplied to the theorem; no extra assumption. |
| `IsPeriodic`: universe parameter for its codomain | typing | Allows either the scalar or vector codomain; no mathematical restriction. |
| `IsPeriodic`: implicit codomain type `E` | typing | Instantiated by ℝ or EuclideanSpace ℝ (Fin d), as appropriate. |
| `IsPeriodic`: function argument `f : EuclideanSpace ℝ (Fin d) → E` | typing | The scalar or vector slice already listed; there are no proof fields. |
| `IsPeriodic`: coordinate binder `i : Fin d` in the lattice-vector embedding | typing | Converts the ith integer coordinate to a real coordinate. |
| `partialDeriv`: implicit dimension `d : ℕ` | typing | The theorem’s existing Euclidean dimension. |
| `partialDeriv`: index `i : Fin d` | typing | Selects the corresponding unit coordinate vector. |
| `partialDeriv`: function `f : EuclideanSpace ℝ (Fin d) → ℝ` | typing | The function whose derivative is evaluated; hm/hmx/hb supply its needed differentiability. |
| `partialDeriv`: point `x : EuclideanSpace ℝ (Fin d)` | typing | Evaluation point in `fderiv ℝ f x (EuclideanSpace.single i 1)`. |
| `euclideanCell`: dimension `d : ℕ` | typing | The theorem’s existing dimension fixes the unit fundamental cell. |
| `euclideanCell`: point binder `x : EuclideanSpace ℝ (Fin d)` | typing | A point in the set comprehension defining the half-open cell. |
| `euclideanCell`: coordinate binder `i : Fin d` | typing | Requires 0<xᵢ≤1 for every coordinate. |

No project-defined hypothesis bundle occurs. In particular, these statements do not take a `SmoothPeriodic` structure; the linked note title does not introduce its `smooth` field into these signatures. The only project definitions in these statement closures are the periodicity predicate, coordinate derivative, and (where integrated) unit cell, whose arguments and bodies are examined here. Upstream Euclidean norm/inner-product and measure instances provide the standard concrete structures, with no hidden premise on the solution.

## Source versus note, note versus Lean, and proof sketch

The note, challenge (`EntropyDissipation.lean:73`) and production signature (`lean/PDEBase/FokkerPlanck/EntropyDissipation.lean:798`) state all three source inequalities. The powers m³ and m in the dissipation denominators, the drift weight 1/m in the inverse entropy, the unweighted drift in the log entropy, and the coefficient one in the m log m dissipation all agree. The log inequality is reversed into ≤ notation without reversing its meaning. All three time functionals are additionally proved C¹.

Constants are quantified before d,T,m,b, so neither C nor c can depend on those data. This is at least as strong as the displayed source quantification and is justified by the source's weighted Cauchy calculation. Independently, set A=|Dm|/m^(3/2), B=|b|/sqrt(m). Then 2AB−2A²≤B²−A²≤B²−A²/2 proves the first inequality. For log m, write q=D log m; |q|²−b·q≥|q|²/2−|b|²/2≥|q|²/2−|b|². For m log m, the identity is E′=∫Dm·b−∫|Dm|²/m and Cauchy bounds its first term. Thus C=1 and c=1/2 work simultaneously and independently of dimension or data. The C¹/C² version follows by the entropy computation with φ=1/z, log z, z log z on the positive range. This checks the regularity generalization authorized by plan.md §14.

I visually verified pp. 36–37. The note correctly flags the printed proof's mistaken first two choices φ(z)=1/z² and φ(z)=1/z; the displayed identities correspond to 1/z and log z. The statement is faithful to the displayed formulas, and the corrected reading is explicit. There is currently no GPV file under `paper_registry/misprints/`, so that source misprint still needs the repository's separate register entry; the user limited this audit to comparison files. This bookkeeping gap does not alter the audited theorem.

## Definitions, non-vacuity, and traps

`IsPeriodic` has precisely the body f(x+k)=f(x) for every integer vector k. Its carrier is ordinary functions on Euclidean space; equality is pointwise. It characterizes periodic lifts exactly and makes no representative choice. `partialDeriv i f x` is the Fréchet derivative applied to the ith unit vector, so its body and carrier agree with a classical coordinate derivative under the stated differentiability assumptions. Spatial derivatives of m exist through order two, drift derivatives through order one, and the time derivative exists within [0,T]; T>0 supplies unique derivatives even at the two endpoints. Neither a zero `fderiv` fallback nor an arbitrary `Classical.choose` enters the assertion. Dimension zero has one spatial point, no coordinate directions, and the PDE reduces to m_t=0, so it remains a meaningful true boundary case.

`euclideanCell d` is exactly {x | ∀i, 0<xᵢ≤1}. Its carrier is Euclidean space with ordinary Lebesgue measure, its volume is one, and periodic integration over it agrees with torus integration. No quotient representative is chosen in these formulas; integer translates of the cell give the same integral. The cell's closure is compact, and all integrands extend continuously to it, giving genuine integrability. This uses continuity on the closure, not merely the incorrect blanket implication “continuous on a bounded open set ⇒ integrable.”

The positive density and compact closed space-time cell give a strictly positive minimum. Reciprocals, logarithms and derivatives of entropy functions are therefore evaluated on their smooth domains; no zero-denominator or log-zero convention is used. The constant solution m=1 with b=0 supplies a non-vacuous example for every positive T and every dimension.

The statements are standard scalar periodic PDE results with a finite-dimensional vector drift, so the target-space assumptions are explicit. There is no compact-support density assertion, dual identification of L∞ with L¹, or extraction of a weak subsequence from mere L¹ boundedness. Readability is good: coordinate sums express standard divergence and Laplacian, and every premise has a conventional PDE meaning.

## Mechanical warnings and audit scope

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no warning for this statement and no zero-argument `Prop` warning in its closure. Its two failures were stale generated book/status editions; its other messages concerned unrelated GPSM task states and a project-wide count of upstream declarations without notes. None is a hidden hypothesis of this theorem. This is a fidelity audit of the actual source, note, challenge and production signature, not a new compilation or approval record. No other comparison was consulted before this comparison was written.

Verdict: PASS — The three full inequalities, powers, signs and genuinely universal constants agree with the source and the note; positive density and regularity prevent junk values.
