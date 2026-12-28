# Signed-Riesz-Representation: Claude audit

Verdict: PASS. The Lean states Brezis's Theorem 4.31, the existence and uniqueness of a signed Borel measure representing a continuous linear functional on C. Brezis states it on Ω̄ with Ω bounded open in R^N. The Lean states it on an arbitrary compact metric space K with its Borel σ-algebra. This is a generalization of the setting that plan.md section 14 allows. Its identified use is the compact cylinder closure [0,T] × Ω̄ in Gomes–Ricciardi, and my proof sketch below shows it is true. Ω̄ is a compact metric space, so Brezis's statement is an instance. The vector-measure integral has no junk value here, because continuous functions on compact K are bounded and Borel, hence integrable against the finite variation.

## Premises from the source (read before the Lean)

Source: Brezis (2011), `literature/books/foundations/Brezis2011.pdf`, Section 4.5, Comment 3, printed pp. 115–116, Theorem 4.31.

- Standing: real scalars (Chapters 1–10).
- Setting (p. 115): Ω ⊆ R^N is a bounded open set, E = C(Ω̄) has the sup norm, and M(Ω̄) = E′ is the space of Radon measures.
- Theorem 4.31: for every μ ∈ M(Ω̄) there is a unique signed Borel measure ν on Ω̄ with ⟨μ, u⟩ = ∫_Ω̄ u dν for all u ∈ C(Ω̄). This is quantified over every continuous linear functional, with existence and uniqueness of ν among signed Borel measures. "Signed measure" here is finite, since it takes real values.
- Brezis Problem 24 (pp. 469–472) uses the same M(K) for a general compact metric K, but does not restate Theorem 4.31 there.

## Note against source

The Statement has K compact metric with the Borel σ-algebra and ℓ continuous linear on C(K, R). It concludes that there is a unique finite signed Borel ν with ℓ(u) = ∫ u dν. This is Theorem 4.31 with Ω̄ generalized to K, and the Fidelity section says so. That generalization is in a plan document (`docs/GR_VARIATIONAL_PLAN.md`, B6 and G7) written by an agent, not a person's decision. I therefore treat it under section 14, with my own sketch.

## Note against Lean

- `ℓ : StrongDual ℝ C(K, ℝ)` is a continuous real linear functional on C(K) with the sup norm.
- `∃! ν : SignedMeasure K` means existence and uniqueness in Mathlib's real-valued (hence finite) signed measures on the Borel σ-algebra (`[BorelSpace K]`).
- `∫ᵛ x, u x ∂•ν` is `VectorMeasure.integral ν u (lsmul ℝ ℝ)`. It is defined as 0 when u is not integrable for `ν.variation`. Here u is continuous and K compact, so u is bounded and Borel measurable, and ν.variation is finite. So u is integrable and the integral is the genuine ∫ u dν = ∫ u dν⁺ − ∫ u dν⁻.
- The challenge `SignedRiesz.lean` has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `K` | typing | carrier |
| `[MetricSpace K]`, `[CompactSpace K]` | ruled | Generalization of Ω̄ (Ω bounded open in R^N) allowed by plan.md section 14 (functional analysis in the setting the argument needs; identified use is the cylinder closure in Gomes–Ricciardi). Proof sketch below |
| `[MeasurableSpace K]`, `[BorelSpace K]` | source | "signed Borel measure" |
| `ℓ : StrongDual ℝ C(K, ℝ)` | source | μ ∈ M = (C(Ω̄))′ |

Proof sketch of the generalization. Let K be compact metric. By Hahn–Banach-type lattice decomposition (Brezis Problem 24 D, which is stated for compact metric K), ℓ = ℓ⁺ − ℓ⁻ with ℓ± positive and bounded. By the positive Riesz–Markov–Kakutani theorem on the compact Hausdorff space K, there are finite regular Borel measures m± with ℓ±(u) = ∫ u dm±. Then ν = m⁺ − m⁻ represents ℓ. Uniqueness: if a finite signed Borel ν′ annihilates C(K), then its Jordan parts agree on every closed set F. For the continuous functions u_n(x) = max(0, 1 − n·d(x, F)), which decrease to 1_F, dominated convergence gives ν′⁺(F) = ν′⁻(F). Closed sets form a π-system generating the Borel σ-algebra, and both parts are finite with equal total mass (take u ≡ 1), so ν′⁺ = ν′⁻ and ν′ = 0. Nothing here uses Euclidean structure.

## Vacuity, junk values, readability

- No hypotheses beyond the setting. Empty K is allowed, and there ℓ = 0 and ν = 0.
- The integral junk value is excluded, as argued above.
- Readable.

## Constants and witnesses

ν depends only on ℓ, and is unique.

## Remark

The Fidelity text is shared with the two sibling notes and mentions coordinate statements that are not this note's concern. That is harmless here.
