# Fidelity comparison: Projected-Gradient-Descent-Step

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VII, §2.2 (approximation of problem (2.3) by a gradient algorithm), printed pp. 200-204: the definition J = G* and Lemma 2.2 (J twice Gâteaux-differentiable, ‖J'(p)‖_∞ ≤ 1, ‖J''(p)‖_{L(Y,Y)} ≤ c₁, equations (2.38)-(2.39), p. 201), the algorithm (2.45)-(2.52), p. 202-203, Lemma 2.3 (eq. (2.53)) with its proof, p. 203-204, and Lemma 2.4 with proof, pp. 204-205. I opened the page images of printed pp. 200-205.

Important context: these lemmas are NOT stated for a general functional. They concern the specific convex functional J = G* on Y = L²(Ω)² of the minimal-surface dual problem, and the specific iteration p^{n+1} = p^n + ρ_n(J'(-p^n) + ∇θⁿ), where J'(-pⁿ)+∇θⁿ is the orthogonal projection of J'(-pⁿ) onto the divergence-free fields. With u = -pⁿ this is u' = P_C(u - ρJ'(u)) for C the affine subspace {div q = -f} (because u ∈ C and P_C(u-ρJ') = u - ρ P_ker J'). The only properties of J that the proofs use are those listed in Lemma 2.2 (twice Gâteaux differentiable with ‖J''‖ ≤ c₁), convexity (for Lemma 2.4) and boundedness of the dual values. The Lean statement is an abstraction of these lemmas to any such J on any convex C in a Hilbert space; by §14 ('the most general version prevails ... readably') this is a permitted generalisation, provided I show the general statement is true. The book's own concrete lemmas are instances of it (J of Lemma 2.2, C the affine subspace).

Premises of Lemma 2.3 (eq. (2.53), p. 203): ρ_n > 0; the algorithm step above; (2.39) ‖J''(p)‖ ≤ c₁ for all p in Y; conclusion J(-p^{n+1}) ≤ J(-pⁿ) + (c₁/2 - 1/ρ_n)‖p^{n+1} - pⁿ‖²_Y. Proof: Taylor along the segment, J'-Lipschitz from (2.39), and the projection identity (2.51) which gives ⟨J'(-pⁿ), -p^{n+1}+pⁿ⟩ = -(1/ρ_n)‖p^{n+1}-pⁿ‖².

## Binder table (`AnalysisBase.Convex.projected_gradient_descent_step`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H`, `NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace` | standing | Y = L²(Ω)² is a real Hilbert space; completeness is not needed by the argument below but is part of the book's setting. |
| `C : Set H`, `hC : Convex ℝ C` | ruled | The book's C is the affine subspace {div q = -f}; the Lean allows any convex set (more general; plan.md section 14 (The setting)). The proof uses convexity of C only for segments and the projection inequality. |
| `J : H → ℝ` | ruled | plan.md section 14 (The setting): an arbitrary functional with the stated regularity, abstracting the book's J = G* to the properties the proof uses (proof sketch below). |
| `J' : H → H`, `hJ' : ∀ x ∈ C, ∀ v, HasDerivAt (t ↦ J (x+t•v)) ⟪J' x, v⟫ 0` | source | J is Gâteaux-differentiable with gradient J' (Riesz representation of the differential in Y), Lemma 2.2. The Lean asks for this only at points of C, weaker than the book's 'in all of Y'. |
| `J'' : H → H →L[ℝ] H`, `hJ'' : ∀ x ∈ C, ∀ v, HasDerivAt (t ↦ J' (x+t•v)) (J'' x v) 0` | source | Lemma 2.2: J' is itself Gâteaux-differentiable with derivative J''(x) ∈ L(Y,Y), (2.42)-(2.43). |
| `c₁ : ℝ`, `hc₁ : ∀ x ∈ C, ‖J'' x‖ ≤ c₁` | source | (2.39), required only on C in the Lean (weaker). The constant c₁ is then automatically ≥ 0 because C contains u. |
| `u u' : H`, `hu : u ∈ C`, `hu' : u' ∈ C` | source | -pⁿ and -p^{n+1} lie in the constraint set. |
| `ρ : ℝ`, `hρ : 0 < ρ` | source | Positive step, (2.56). |
| `hproj : ‖(u - ρ•J' u) - u'‖ = ⨅ w : C, ‖(u - ρ•J' u) - w‖` | ruled | plan.md section 14 (The setting): the step over any convex C, not only the book's affine subspace (proof sketch below). u' is a metric projection of u - ρJ'(u) onto C, i.e. a nearest point of C (a point attaining the infimum; the infimum is over a non-empty subtype and bounded below by 0, so there is no junk value). The book's step is the orthogonal projection onto the affine subspace, which is this for C affine. |

## Proof sketch that the general statement is true

By convexity of C and u, u' ∈ C, the segment u+λd (d = u'-u) lies in C. Nearest-point characterisation: for w ∈ C and t ∈ ]0,1], u'+t(w-u') ∈ C, so ‖z-u'‖² ≤ ‖z-u'-t(w-u')‖² with z = u-ρJ'(u); dividing by t and t ↓ 0 gives ⟨z-u',w-u'⟩ ≤ 0; w = u gives ‖d‖² ≤ ρ⟨J'(u),-d⟩... precisely ⟨J'(u),d⟩ ≤ -‖d‖²/ρ. The map λ ↦ J'(u+λd) has derivative J''(u+λd)d of norm ≤ c₁‖d‖ at each λ ∈ [0,1] (the segment lies in C), so ‖J'(u+λd)-J'(u)‖ ≤ c₁λ‖d‖ by the mean value inequality; λ ↦ J(u+λd) has derivative ⟨J'(u+λd),d⟩, continuous, so J(u') - J(u) = ∫₀¹⟨J'(u+λd),d⟩dλ ≤ ⟨J'(u),d⟩ + c₁‖d‖²/2 ≤ (c₁/2 - 1/ρ)‖d‖². This is the book's proof with the projection inequality replacing (2.51).

## Constants and witnesses

The conclusion J(u') ≤ J(u) + (c₁/2 - 1/ρ)‖u'-u‖² has no existential; c₁ and ρ are the given ones. It is (2.53) with u = -pⁿ, u' = -p^{n+1}.

## Traps

- Junk values: `⨅ w : C` is over a non-empty subtype and bounded below, so it is the true infimum; `HasDerivAt` asserts genuine differentiability, no `fderiv` junk; the operator norm of J''(x) is a real number.
- Vacuity: satisfiable (J(x) = ‖x‖²/2 on ℝ, J' = id, J'' = id, c₁ = 1, C = ℝ).
- Restriction of class: none; the Lean class contains the book's concrete case.
- A different notion: the Lean J'' hypothesis is the book's (2.39) (twice Gâteaux-differentiable with ‖J''‖ ≤ c₁), not a Lipschitz-J' hypothesis, so the notion is the book's own.
- Statement standing alone: every symbol is defined in the Statement. The note says 'metric projection' and gives the formula.
- Attribution: the note and challenge describe the result as Lemma VII.2.3 itself; it is rather an abstraction of that lemma (the book's lemma is the instance for J = G*). I record this in my report; it does not affect truth.
- Mathlib restatement: no (a 393-line module).

Verdict: PASS

Reasons: the Lean statement abstracts the concrete Lemma VII.2.3 (J = G*, C affine) to the structure the proof uses; the printed hypotheses (2.39), the positive step and the conclusion (2.53) are all present, and my sketch shows the general statement is true.
