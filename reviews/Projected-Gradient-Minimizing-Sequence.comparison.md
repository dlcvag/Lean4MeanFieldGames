# Fidelity comparison: Projected-Gradient-Minimizing-Sequence

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VII, §2.2 (approximation of problem (2.3) by a gradient algorithm), printed pp. 200-204: the definition J = G* and Lemma 2.2 (J twice Gâteaux-differentiable, ‖J'(p)‖_∞ ≤ 1, ‖J''(p)‖_{L(Y,Y)} ≤ c₁, equations (2.38)-(2.39), p. 201), the algorithm (2.45)-(2.52), p. 202-203, Lemma 2.3 (eq. (2.53)) with its proof, p. 203-204, and Lemma 2.4 with proof, pp. 204-205. I opened the page images of printed pp. 200-205.

Important context: these lemmas are NOT stated for a general functional. They concern the specific convex functional J = G* on Y = L²(Ω)² of the minimal-surface dual problem, and the specific iteration p^{n+1} = p^n + ρ_n(J'(-p^n) + ∇θⁿ), where J'(-pⁿ)+∇θⁿ is the orthogonal projection of J'(-pⁿ) onto the divergence-free fields. With u = -pⁿ this is u' = P_C(u - ρJ'(u)) for C the affine subspace {div q = -f} (because u ∈ C and P_C(u-ρJ') = u - ρ P_ker J'). The only properties of J that the proofs use are those listed in Lemma 2.2 (twice Gâteaux differentiable with ‖J''‖ ≤ c₁), convexity (for Lemma 2.4) and boundedness of the dual values. The Lean statement is an abstraction of these lemmas to any such J on any convex C in a Hilbert space; by §14 ('the most general version prevails ... readably') this is a permitted generalisation, provided I show the general statement is true. The book's own concrete lemmas are instances of it (J of Lemma 2.2, C the affine subspace).

Premises of Lemma 2.4 (p. 204-205): the sequence ρ_n satisfies (2.56) 0 < c₂ ≤ ρ_n ≤ c₃ < +∞; conclusion: {-pⁿ} is a maximizing sequence of the dual problem (2.13), i.e. -J(-pⁿ) → sup 𝒫*, equivalently J(-pⁿ) → inf of J over the constraint set. The proof uses (2.53) and (2.56) to get monotonicity -J(-pⁿ) ≤ -J(-p^{n+1}) ≤ sup 𝒫*. This step needs c₁/2 - 1/ρ_n ≤ 0, i.e. ρ_n ≤ 2/c₁, which (2.56) does not give: the printed hypothesis (2.56) lacks c₃ < 2/c₁ (a source erratum). It also uses convexity of J (2.61), finiteness of sup 𝒫*, and boundedness of J'(-pⁿ) (specific to the book's J, from (2.38)); the Lean abstraction must replace the last two (see the sketch).

## Binder table (`AnalysisBase.Convex.projected_gradient_minimizing_sequence`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H`, `NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace` | standing | Y = L²(Ω)² Hilbert, as in the sibling note. |
| `C`, `hC : Convex ℝ C` | ruled | plan.md section 14 (The setting): convex C instead of the affine subspace {div p = f}; proof sketch below. |
| `J`, `hJ_conv : ConvexOn ℝ C J` | source | J is convex (used at (2.61)). |
| `hbdd : BddBelow (J '' C)` | typing | Needed so that `sInf (J '' C)` in ℝ is the true infimum (otherwise the real `sInf` of an unbounded-below set is the junk value 0 and the Lean conclusion is false, e.g. J(x)=x on ℝ). In the book sup 𝒫* is used as a finite number ('ℓ ≤ sup 𝒫*', p. 205). The mathematical result also holds with inf = -∞ (J(uₙ) → -∞), but that is not what the source states. Stated in the Statement, so the printed claim is true as mathematics. |
| `J'`, `J''`, `c₁`, `hJ'`, `hJ''`, `hc₁` | source | Lemma 2.2 / (2.39): as in the sibling note, required only on C. |
| `u : ℕ → H`, `hu : ∀ n, u n ∈ C` | source | Iterates -pⁿ in the constraint set. |
| `ρ : ℕ → ℝ`, `c₂ c₃`, `hc₂ : 0 < c₂`, `hρ : ∀ n, c₂ ≤ ρ n ∧ ρ n ≤ c₃` | source | (2.56). |
| `hc₃ : c₁ * c₃ < 2` | standing | The condition c₃ < 2/c₁ that the printed (2.56) omits but its proof uses. Without it the printed statement is false: H = ℝ, C = ℝ, J(x) = x², c₁ = 2, ρₙ = 1 = c₂ = c₃ gives u_{n+1} = -uₙ and J(uₙ) = u₀² ↛ 0 = inf J. So it is a correction of the source (possible erratum), not an excess hypothesis. The Lean form c₁c₃ < 2 avoids dividing by c₁ = 0. |
| `hproj : ∀ n, ‖(uₙ - ρₙ•J' uₙ) - u_{n+1}‖ = ⨅ w : C, ‖(uₙ - ρₙ•J' uₙ) - w‖` | ruled | plan.md section 14 (The setting): the step over any convex C (proof sketch below). u_{n+1} is a nearest point of C to uₙ - ρₙJ'(uₙ); equals the book's step when C is affine. No junk (non-empty subtype, bounded below). |

## Proof sketch that the general statement is true

Let δ = 1/c₃ - c₁/2 > 0 (c₁c₃ < 2 and c₃ ≥ c₂ > 0), Δₙ = u_{n+1}-uₙ. As in the sibling note, J(u_{n+1}) ≤ J(uₙ) - δ‖Δₙ‖², so J(uₙ) decreases to some ℓ ≥ m := inf_C J (finite by hbdd) and Σ‖Δₙ‖² < ∞. Suppose w ∈ C with J(w) < ℓ. (i) Convexity and differentiability: J(w) ≥ J(uₙ) + ⟨J'(uₙ), w-uₙ⟩. (ii) The projection inequality gives ρₙ⟨J'(uₙ), w-u_{n+1}⟩ ≥ -⟨Δₙ, w-u_{n+1}⟩, so ⟨J'(uₙ), w-u_{n+1}⟩ ≥ -‖Δₙ‖‖w-u_{n+1}‖/c₂. (iii) The Taylor bound gives ⟨J'(uₙ),Δₙ⟩ ≥ J(u_{n+1}) - J(uₙ) - c₁‖Δₙ‖²/2 → 0. (iv) Since Σ‖Δₙ‖² < ∞ we have liminf n‖Δₙ‖² = 0, and ‖u_{n+1}-u₀‖ ≤ Σ_{k≤n}‖Δ_k‖ ≤ (n+1)^{1/2}(Σ‖Δ_k‖²)^{1/2}, so along a subsequence ‖Δₙ‖‖w-u_{n+1}‖ → 0. Combining (i)-(iv), J(w) ≥ ℓ - o(1) along that subsequence, i.e. J(w) ≥ ℓ, a contradiction. So ℓ = m, and J(uₙ) → m. (This replaces the book's use of boundedness of J'(-pⁿ) from (2.38), which is specific to its J.)

## Constants and witnesses

The conclusion is a convergence statement J(uₙ) → inf_C J; no witnesses. Matches 'maximizing sequence' under u = -p.

## Traps

- Junk values: `sInf (J '' C)` is the true infimum because J '' C is non-empty (u 0 ∈ C) and bounded below (hbdd); `⨅ w : C` as before. Not junk.
- Vacuity: satisfiable (J(x) = x²/2 on ℝ, c₁ = 1, ρₙ = 1, c₃ = 1, C = ℝ).
- Restriction of class: none; hbdd is justified as typing/standing above. The unrestricted statement would conclude Tendsto to the extended-real infimum without hbdd; the source does not state that.
- Extra hypothesis without which the printed statement is false: hc₃ (see above). Possible source erratum: (2.56) should read 0 < c₂ ≤ ρₙ ≤ c₃ < 2/c₁.
- Statement standing alone: the Statement displays the projection condition, defines all symbols, and states c₁c₃ < 2 and the boundedness hypothesis. LaTeX throughout.
- Mathlib restatement: no (a long proof).
- Attribution: as in the sibling note, the Lean is an abstraction of Lemma VII.2.4 rather than the lemma itself.

Verdict: PASS

Reasons: the Lean statement abstracts Lemma VII.2.4 with its hypotheses (2.56), convexity, and (2.39); the one added hypothesis c₁c₃ < 2 is a necessary correction of the source (counterexample above), hbdd is a typing necessity, and I proved the general statement true.
