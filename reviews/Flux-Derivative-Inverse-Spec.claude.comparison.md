# Flux-Derivative-Inverse-Spec: Claude fidelity audit

Verdict: PASS. The Lean statement says exactly what the note says: under F ∈ C²(ℝ) and F'' ≥ θ > 0, `fluxDerivInv F = Function.invFun (deriv F)` is a two-sided inverse of F', strictly increasing, C¹, and (1/θ)-Lipschitz from above on ordered pairs. All of this is true, and each part is a property Evans states or uses for G = (F')⁻¹ in §3.4.2–3.4.4. One remark on the Fidelity text, which does not change the verdict: Evans assumes F ∈ C² (not C^∞) in §3.4.4, so the claim that Evans assumes C^∞ "throughout §3.4.2–§3.4.4" is accurate only for §3.4.2.

## Premises, from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.4.1–3.4.4, printed pp. 142–155.

- (18), p. 142: F is uniformly convex, meaning F'' ≥ θ > 0 for some constant θ; "thus in particular F' is strictly increasing".
- §3.4.2, p. 144: "Since F is uniformly convex, F' is strictly increasing and onto. Write (28) G := (F')⁻¹". Theorem 1 there assumes F smooth.
- Proof of Theorem 1, p. 145: L(v) = vG(v) − F(G(v)), L'(v) = G(v), L''(v) = G'(v) > 0, so Evans uses that G is differentiable.
- §3.4.3, Lemma proof, p. 149: "we may assume … that G is Lipschitz continuous", with Lip(G) used quantitatively.
- §3.4.4, p. 153: "We continue to assume F is uniformly convex and C², and as before we write G = (F')⁻¹"; Theorem 4 step 2, p. 155, uses G Lipschitz.
- Quantifiers: one fixed F and θ > 0, the inverse G a function on all of ℝ.

## Comparison of source and note

The note collects: (1) G ∘ F' = id and F' ∘ G = id (Evans: F' strictly increasing and onto, G its inverse); (2) G strictly increasing (immediate from (1)); (3) G ∈ C¹ (Evans uses G' and L'' = G' > 0); (4) G(y₂) − G(y₁) ≤ (y₂ − y₁)/θ for y₁ ≤ y₂ (the Lipschitz property Evans uses, with the explicit constant 1/θ that follows from F'' ≥ θ). The constant 1/θ is not printed by Evans, but it is the immediate quantitative form of "G is Lipschitz" under (18), and the Fidelity section says the note formalizes "the properties of G used in Evans", which is accurate. Under global F'' ≥ θ, no redefinition off a bounded interval is needed. Nothing in the source is lost; the regularity hypothesis C² matches §3.4.4 and is weaker than §3.4.2's smoothness.

## Comparison of note and Lean

- `fluxDerivInv F := Function.invFun (deriv F)` (`lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean`). `invFun` uses a choice, but once `deriv F` is bijective (which the statement proves), `invFun` is the unique two-sided inverse, so no arbitrary choice survives in the conclusion.
- `Function.LeftInverse (fluxDerivInv F) (deriv F)` is G(F'(z)) = z; `Function.RightInverse (fluxDerivInv F) (deriv F)` is F'(G(y)) = y. Matches note items 1.
- `StrictMono`, `ContDiff ℝ 1`, and the inequality with `(y₂ - y₁) / θ` match items 2–4.
- `deriv F` and `deriv (deriv F)` are genuine derivatives everywhere because of `ContDiff ℝ 2 F`; division by θ is under θ > 0.

Proof sketch of truth: F' − θ·id is nondecreasing (its derivative F'' − θ ≥ 0), so F'(b) − F'(a) ≥ θ(b − a) for a ≤ b; hence F' is strictly increasing and unbounded both ways, continuous, so bijective by the intermediate value theorem. For y₁ ≤ y₂ put aᵢ = G(yᵢ), a₁ ≤ a₂ by monotonicity, and θ(a₂ − a₁) ≤ y₂ − y₁. The inverse function theorem gives G'(y) = 1/F''(G(y)), continuous since F'' is continuous and ≥ θ > 0.

Vacuity: F(z) = z²/2, θ = 1.

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `F : ℝ → ℝ` | source | the flux |
| `hF : ContDiff ℝ 2 F` | source | Evans §3.4.4, p. 153: F is C² |
| `θ : ℝ` | source | (18) |
| `hθ : 0 < θ` | source | (18) |
| `hF'' : ∀ z, θ ≤ deriv (deriv F) z` | source | (18), F'' ≥ θ |

## Constants and witnesses

The Lipschitz constant 1/θ depends only on θ, as the source's uniform convexity suggests; G depends only on F.

## Readability and known traps

All hypotheses are standard. No junk derivative, integral or division. No challenge exists (none expected).
