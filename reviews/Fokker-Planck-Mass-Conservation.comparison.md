# Fidelity comparison — Fokker-Planck-Mass-Conservation

Auditor: codex (OpenAI), 2026-11-24.

## Source reconstruction (written before reading the note body, Lean or challenge)

Citation checked: `GPV` in `bibliography/mfgv10_nn.bib` is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016). The local source is `literature/books/GomesPimentelVoskanyan2016.pdf`. Chapter 4, pp. 35–37, sets the spatial domain to the standard unit torus R^d/Z^d with its unit-volume Lebesgue measure. Time is [0,T]; b(x,t) is a smooth periodic vector field and m is a smooth solution of m_t + div(bm) = Δm, with m(x,0)=m₀(x). The chapter initially assumes smooth nonnegative probability initial density, and (except when proving positivity) positive smooth solutions. All spatial and temporal variables are universally quantified on this cylinder.

Source: Proposition 4.1, p. 35. For every smooth solution of either transport (4.1) or diffusion (4.2) with initial data as in (4.3), ∫m(x,t) dx = 1 for every t in its existence interval, since ∫m₀=1. The Fokker–Planck branch integrates m_t=Δm−div(bm); both spatial integrals vanish on the torus. More generally this proves ∫m(t)=∫m(0) without any sign or normalization premise. There are no existential constants or chosen witnesses. The requested Fokker–Planck result is this branch of the two-equation source proposition.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (including zero) | ruled | plan.md section 14: explicit Euclidean/periodic setting; the zero-dimensional case is checked below. |
| `T : ℝ` | standing | Chapter 4 fixes the time horizon. |
| `hT : 0 < T` | standing | A genuine positive time interval; it also gives unique one-sided derivatives at its ends. |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | standing | Scalar density; total extension away from the cylinder carries no hypothesis or conclusion. |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | standing | The smooth finite-dimensional drift from (4.2). |
| `m₀ : EuclideanSpace ℝ (Fin d) → ℝ` | source | The initial function in (4.3), with sign and mass deliberately unrestricted. |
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
| `hm₀ : ∀ x, m(x,0)=m₀(x)` | source | Initial condition (4.3); it supplies continuity and integrability of m₀. |
| `euclideanCell`: dimension `d : ℕ` | typing | The theorem’s existing dimension fixes the unit fundamental cell. |
| `euclideanCell`: point binder `x : EuclideanSpace ℝ (Fin d)` | typing | A point in the set comprehension defining the half-open cell. |
| `euclideanCell`: coordinate binder `i : Fin d` | typing | Requires 0<xᵢ≤1 for every coordinate. |

No project-defined hypothesis bundle occurs. In particular, these statements do not take a `SmoothPeriodic` structure; the linked note title does not introduce its `smooth` field into these signatures. The only project definitions in these statement closures are the periodicity predicate, coordinate derivative, and (where integrated) unit cell, whose arguments and bodies are examined here. Upstream Euclidean norm/inner-product and measure instances provide the standard concrete structures, with no hidden premise on the solution.

## Source versus note, note versus Lean, and proof sketch

The production signature (`ClassicalBasics.lean:559`) and independent challenge (`ClassicalBasics.lean:53`) assert equality of the entire mass at each t∈[0,T] with the mass of m₀; the note says exactly that. The source fixes the latter to one. Omitting sign and normalization therefore strengthens the mass conservation principle, and the Fidelity section openly identifies the change. The requested result is specifically the FP branch of Proposition 4.1; the title and Statement do not claim the transport branch. There are no existential constants or chosen witnesses.

The concrete, weaker-regularity statement is permitted by plan.md §14 and has this independent proof. Joint C¹ regularity gives continuity of m_t on the compact cell × time interval, so differentiating M(t)=∫m(x,t) is valid with one-sided derivatives at the endpoints. At each time, C² spatial m and C¹ b give integrable Δm and div(bm). Every first coordinate derivative of the periodic flux, and every derivative of a periodic first derivative of m, integrates to zero by cancellation of opposite faces. Hence M′=0. The fundamental theorem of calculus gives M(t)=M(0)=∫m₀. This requires no positivity or prescribed mass and shows why the generalization is valid.

## Definitions, non-vacuity, and traps

`IsPeriodic` has precisely the body f(x+k)=f(x) for every integer vector k. Its carrier is ordinary functions on Euclidean space; equality is pointwise. It characterizes periodic lifts exactly and makes no representative choice. `partialDeriv i f x` is the Fréchet derivative applied to the ith unit vector, so its body and carrier agree with a classical coordinate derivative under the stated differentiability assumptions. Spatial derivatives of m exist through order two, drift derivatives through order one, and the time derivative exists within [0,T]; T>0 supplies unique derivatives even at the two endpoints. Neither a zero `fderiv` fallback nor an arbitrary `Classical.choose` enters the assertion. Dimension zero has one spatial point, no coordinate directions, and the PDE reduces to m_t=0, so it remains a meaningful true boundary case.

`euclideanCell d` is exactly {x | ∀i, 0<xᵢ≤1}. Its carrier is Euclidean space with ordinary Lebesgue measure, its volume is one, and periodic integration over it agrees with torus integration. No quotient representative is chosen in these formulas; integer translates of the cell give the same integral. The cell's closure is compact, and all integrands extend continuously to it, giving genuine integrability. This uses continuity on the closure, not merely the incorrect blanket implication “continuous on a bounded open set ⇒ integrable.”

Constant m=c and b=0 satisfy the equation; take c≥0 when auditing nonnegativity. There is no denominator in the statement. Neither normalization nor positivity of the solution is smuggled into the premises.

The statements are standard scalar periodic PDE results with a finite-dimensional vector drift, so the target-space assumptions are explicit. There is no compact-support density assertion, dual identification of L∞ with L¹, or extraction of a weak subsequence from mere L¹ boundedness. Readability is good: coordinate sums express standard divergence and Laplacian, and every premise has a conventional PDE meaning.

## Mechanical warnings and audit scope

The read-only `python3 tools/mfg.py coherence` run on 2026-11-24 emitted no warning for this statement and no zero-argument `Prop` warning in its closure. Its two failures were stale generated book/status editions; its other messages concerned unrelated GPSM task states and a project-wide count of upstream declarations without notes. None is a hidden hypothesis of this theorem. This is a fidelity audit of the actual source, note, challenge and production signature, not a new compilation or approval record. No other comparison was consulted before this comparison was written.

Verdict: PASS — The source's FP mass-conservation assertion is retained, the stronger arbitrary-mass formulation is explicit and justified, and every integral and derivative is genuine.
