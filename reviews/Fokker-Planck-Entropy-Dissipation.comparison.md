# Fidelity comparison — Fokker-Planck-Entropy-Dissipation

Auditor: codex (OpenAI), 2026-11-24.

## Source reconstruction (written before reading the note body, Lean or challenge)

Citation checked: `GPV` in `bibliography/mfgv10_nn.bib` is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The local source is `literature/books/GomesPimentelVoskanyan2016.pdf`. Chapter 4, pp. 35–37, sets the spatial domain to the standard unit torus R^d/Z^d with its unit-volume Lebesgue measure. Time is [0,T]; b(x,t) is a smooth periodic vector field and m is a smooth solution of m_t + div(bm) = Δm, with m(x,0)=m₀(x). The chapter initially assumes smooth nonnegative probability initial density, and (except when proving positivity) positive smooth solutions. All spatial and temporal variables are universally quantified on this cylinder.

Source: Proposition 4.4, p. 36, formulas (4.5)–(4.6). For every smooth positive solution m, every scalar φ ∈ C²(R), and every time in its interval of smooth existence, Eφ(t)=∫φ(m(x,t)) dx has derivative satisfying Eφ′ + ∫div(b)(mφ′(m)−φ(m)) = −∫φ″(m)|Dm|² and equivalently Eφ′ − ∫mφ″(m)Dm·b = −∫φ″(m)|Dm|². No auxiliary estimate or a priori differentiation-under-the-integral assertion is a premise. There is no existential estimate constant; the derivative is determined by m,b,φ,t. Probability normalization is standing context but unused in this identity.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (including zero) | ruled | plan.md section 14: explicit Euclidean/periodic setting; the zero-dimensional case is checked below. |
| `T : ℝ` | standing | Chapter 4 fixes the time horizon. |
| `hT : 0 < T` | standing | A genuine positive time interval; it also gives unique one-sided derivatives at its ends. |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | standing | Scalar density; total extension away from the cylinder carries no hypothesis or conclusion. |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | standing | The smooth finite-dimensional drift from (4.2). |
| `φ : ℝ → ℝ` | source | The arbitrary entropy function of Proposition 4.4. |
| `hm`: joint `ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14, concrete calculus with the hypotheses the argument needs; weakening of the source C∞ hypothesis justified by the proof sketch below. |
| `hmx`: every `t ∈ Icc 0 T` has `ContDiff ℝ 2 (m(·,t))` | ruled | plan.md section 14; two spatial derivatives suffice, as checked below. |
| `hm_per`: every time slice of m is `IsPeriodic` | standing | m is a function on R^d/Z^d. |
| `hm_pos : ∀ x, ∀ t ∈ Icc 0 T, 0 < m(x,t)` | source | Proposition 4.4 explicitly assumes m>0. |
| `hb`: joint `ContDiffOn ℝ 1 b (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14; only first drift derivatives enter the proof. |
| `hb_per`: every time slice of b is `IsPeriodic` | standing | The drift is defined on the torus. |
| `hφ : ContDiffOn ℝ 2 φ (Ioi 0)` | ruled | plan.md section 14: concrete calculus; locality on the positive range suffices, by the independent sketch below. |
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

The two displayed source identities (4.5)–(4.6) agree with the note, challenge (`EntropyDissipation.lean:29`) and production statement (`lean/PDEBase/FokkerPlanck/EntropyDissipation.lean:442`). In particular the second identity subtracts the drift integral, φ″ is the second ordinary derivative, and |Dm|² is the Euclidean norm squared. Both identities are concluded together, and C¹ regularity of the entropy functional is an additional genuine conclusion. There are no existential constants or free witnesses.

The note explicitly describes the weaker C¹ space-time/C² slice regularity, local C²((0,∞)) entropy domain, and zero-dimensional extension. They are legitimate concrete-calculus generalizations under plan.md §14. My proof check is as follows. The composition φ(m) has a continuous within-time derivative φ′(m)m_t on the compact cylinder. Differentiate its integral; substitute m_t=Δm−div(bm); apply spatial integration by parts using the C² slices and C¹ drift. Opposite faces cancel by periodicity, yielding E′=−∫φ″(m)|Dm|²+∫mφ″(m)Dm·b. Integrating div[b(mφ′(m)−φ(m))] gives zero and changes this into (4.5). All operations use φ only in a compact positive range; a C² extension from that range also directly recovers the printed φ∈C²(R) version. Mass one plays no role. This proves the stated generalization rather than presuming it from a green build.

There is no loss of the source's FP assertion or replacement by an assumed integration formula.

## Definitions, non-vacuity, and traps

`IsPeriodic` has precisely the body f(x+k)=f(x) for every integer vector k. Its carrier is ordinary functions on Euclidean space; equality is pointwise. It characterizes periodic lifts exactly and makes no representative choice. `partialDeriv i f x` is the Fréchet derivative applied to the ith unit vector, so its body and carrier agree with a classical coordinate derivative under the stated differentiability assumptions. Spatial derivatives of m exist through order two, drift derivatives through order one, and the time derivative exists within [0,T]; T>0 supplies unique derivatives even at the two endpoints. Neither a zero `fderiv` fallback nor an arbitrary `Classical.choose` enters the assertion. Dimension zero has one spatial point, no coordinate directions, and the PDE reduces to m_t=0, so it remains a meaningful true boundary case.

`euclideanCell d` is exactly {x | ∀i, 0<xᵢ≤1}. Its carrier is Euclidean space with ordinary Lebesgue measure, its volume is one, and periodic integration over it agrees with torus integration. No quotient representative is chosen in these formulas; integer translates of the cell give the same integral. The cell's closure is compact, and all integrands extend continuously to it, giving genuine integrability. This uses continuity on the closure, not merely the incorrect blanket implication “continuous on a bounded open set ⇒ integrable.”

The positive density and compact closed space-time cell give a strictly positive minimum. Reciprocals, logarithms and derivatives of entropy functions are therefore evaluated on their smooth domains; no zero-denominator or log-zero convention is used. The constant solution m=1 with b=0 supplies a non-vacuous example for every positive T and every dimension.

The statements are standard scalar periodic PDE results with a finite-dimensional vector drift, so the target-space assumptions are explicit. There is no compact-support density assertion, dual identification of L∞ with L¹, or extraction of a weak subsequence from mere L¹ boundedness. Readability is good: coordinate sums express standard divergence and Laplacian, and every premise has a conventional PDE meaning.

## Mechanical warnings and audit scope

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no warning for this statement and no zero-argument `Prop` warning in its closure. Its two failures were stale generated book/status editions; its other messages concerned unrelated GPSM task states and a project-wide count of upstream declarations without notes. None is a hidden hypothesis of this theorem. This is a fidelity audit of the actual source, note, challenge and production signature, not a new compilation or approval record. No other comparison was consulted before this comparison was written.

Verdict: PASS — Both full entropy identities are faithfully expressed; the explicit regularity and positive-range generalizations are true by the preceding calculation, with no excess hypotheses or junk-valued operations.
