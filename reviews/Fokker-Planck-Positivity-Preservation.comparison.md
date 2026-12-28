# Fidelity comparison — Fokker-Planck-Positivity-Preservation

Auditor: codex (OpenAI), 2026-11-24.

## Source reconstruction (written before reading the note body, Lean or challenge)

Citation checked: `GPV` in `bibliography/mfgv10_nn.bib` is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The local source is `literature/books/GomesPimentelVoskanyan2016.pdf`. Chapter 4, pp. 35–37, sets the spatial domain to the standard unit torus R^d/Z^d with its unit-volume Lebesgue measure. Time is [0,T]; b(x,t) is a smooth periodic vector field and m is a smooth solution of m_t + div(bm) = Δm, with m(x,0)=m₀(x). The chapter initially assumes smooth nonnegative probability initial density, and (except when proving positivity) positive smooth solutions. All spatial and temporal variables are universally quantified on this cylinder.

Source: Proposition 4.3, p. 36. For every smooth solution of either transport (4.1) or diffusion (4.2), if m₀(x)≥0 for every x then m(x,t)≥0 for every x and every t∈[0,T]. Positivity of m is a conclusion here, overriding the chapter's positive-solution convention, rather than an assumed premise. The initial mass-one assumption is not used in the order-preservation claim. The proof uses a positive terminal test function and the adjoint equation. No universal lower positive bound for m is concluded, and no extra maximum-principle hypothesis is assumed. There are no existential constants or witnesses in the conclusion.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (including zero) | ruled | plan.md section 14: explicit Euclidean/periodic setting; the zero-dimensional case is checked below. |
| `T : ℝ` | standing | Chapter 4 fixes the time horizon. |
| `hT : 0 < T` | standing | A genuine positive time interval; it also gives unique one-sided derivatives at its ends. |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | standing | Scalar density; total extension away from the cylinder carries no hypothesis or conclusion. |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | standing | The smooth finite-dimensional drift from (4.2). |
| `m₀ : EuclideanSpace ℝ (Fin d) → ℝ` | source | Initial density from (4.3). |
| `hm`: joint `ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | ruled | plan.md section 14, concrete calculus with the hypotheses the argument needs; weakening of the source C∞ hypothesis justified by the proof sketch below. |
| `hmx`: every `t ∈ Icc 0 T` has `ContDiff ℝ 2 (m(·,t))` | ruled | plan.md section 14; two spatial derivatives suffice, as checked below. |
| `hm_per`: every time slice of m is `IsPeriodic` | standing | m is a function on R^d/Z^d. |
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
| `hm₀ : ∀ x, m(x,0)=m₀(x)` | source | The source initial condition. |
| `hm₀_nonneg : ∀ x, 0≤m₀(x)` | source | The hypothesis, not the conclusion, of Proposition 4.3. |
| Universal conclusion point `x` | source | Nonnegativity is pointwise for every spatial point. |

No project-defined hypothesis bundle occurs. In particular, these statements do not take a `SmoothPeriodic` structure; the linked note title does not introduce its `smooth` field into these signatures. The only project definitions in these statement closures are the periodicity predicate, coordinate derivative, and (where integrated) unit cell, whose arguments and bodies are examined here. Upstream Euclidean norm/inner-product and measure instances provide the standard concrete structures, with no hidden premise on the solution.

## Source versus note, note versus Lean, and proof sketch

The note's mathematics, production signature (`ClassicalBasics.lean:687`) and challenge (`ClassicalBasics.lean:102`) all assert m₀≥0 ⇒ m≥0 on the whole closed time interval. They never assume positivity of m. The FP equation, initial equality and nonnegative-data hypothesis are present. The source's normalization is deliberately omitted, and that omission is harmless for this order property. The result is clearly the FP branch of Proposition 4.3, with no claim to prove its transport branch here. No existential constant or chosen witness appears.

My proof sketch validating the regularity generalization under plan.md §14: continuity of div b on the compact periodic cylinder gives |div b|≤M. Choose λ>M and w=e^(−λt)m. If w is negative anywhere it attains a negative global minimum on the compact cell × [0,T], with its time t₀>0. Periodicity makes this a genuine spatial local minimum even if the representative lies on a cell face. Thus Dm=0 and Δm≥0 there. At the time minimum the within-time derivative satisfies w_t≤0 (including t₀=T), giving m_t≤λm. The PDE gives 0≤m_t+(div b)m≤(λ+div b)m<0, contradiction. Only the stated joint C¹ and spatial C² regularity is used; unit mass and strict positivity are unnecessary.

Citation correction: the Fidelity prose twice calls this “equation (4.6)” on p. 36. The actual source's Proposition 4.3 has an unnumbered positivity assertion; (4.6) is the second entropy identity in Proposition 4.4. The proposition, page and mathematical assertion are otherwise correctly identified, so this is a locator typo rather than a statement mismatch.

## Definitions, non-vacuity, and traps

`IsPeriodic` has precisely the body f(x+k)=f(x) for every integer vector k. Its carrier is ordinary functions on Euclidean space; equality is pointwise. It characterizes periodic lifts exactly and makes no representative choice. `partialDeriv i f x` is the Fréchet derivative applied to the ith unit vector, so its body and carrier agree with a classical coordinate derivative under the stated differentiability assumptions. Spatial derivatives of m exist through order two, drift derivatives through order one, and the time derivative exists within [0,T]; T>0 supplies unique derivatives even at the two endpoints. Neither a zero `fderiv` fallback nor an arbitrary `Classical.choose` enters the assertion. Dimension zero has one spatial point, no coordinate directions, and the PDE reduces to m_t=0, so it remains a meaningful true boundary case.

Constant m=c and b=0 satisfy the equation; take c≥0 when auditing nonnegativity. There is no denominator in the statement. Neither normalization nor positivity of the solution is smuggled into the premises.

The statements are standard scalar periodic PDE results with a finite-dimensional vector drift, so the target-space assumptions are explicit. There is no compact-support density assertion, dual identification of L∞ with L¹, or extraction of a weak subsequence from mere L¹ boundedness. Readability is good: coordinate sums express standard divergence and Laplacian, and every premise has a conventional PDE meaning.

## Mechanical warnings and audit scope

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no warning for this statement and no zero-argument `Prop` warning in its closure. Its two failures were stale generated book/status editions; its other messages concerned unrelated GPSM task states and a project-wide count of upstream declarations without notes. None is a hidden hypothesis of this theorem. This is a fidelity audit of the actual source, note, challenge and production signature, not a new compilation or approval record. No other comparison was consulted before this comparison was written.

Verdict: PASS — The source's pointwise nonnegativity conclusion and its actual premises are preserved; no positivity hypothesis is hidden, and the lower regularity and omitted normalization are justified.
