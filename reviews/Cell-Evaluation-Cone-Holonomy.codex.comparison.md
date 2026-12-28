# Fidelity comparison: Cell-Evaluation-Cone-Holonomy

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-convextorus.tex:408–426, Proposition 6.7. Fix n and h>0 and the preceding G_0. For every Radon measure mu in the dual cone (its integral against every member of G_0 is nonnegative) and every C^2 function psi on T^n, the integral of v dot Dpsi(y) against mu is zero. The proof puts both (v dot Dpsi,psi) and its negative into F_0. Thus the integrand is continuous and periodic on the compact cylinder. There is no probability normalization assumption on mu.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `h : ℝ` | standing |
| `hh : 0 < h` | standing |
| `h : ℝ` unrestricted in the continuity-only target | ruled (plan.md section 14, The setting; proof sketch below) |
| `ψ : ℝⁿ → ℝ` | source |
| `hψ : ContDiff ℝ 2 ψ` | source |
| `hψ_per : IsPeriodic ψ` | standing |
| `Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| `Λ` value map | ruled (plan.md section 14, The setting; proof sketch below) |
| `Λ.map_add` | ruled (plan.md section 14, The setting; proof sketch below) |
| `Λ.map_smul` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hΛ : ∀ f, f.1 ∈ evalConeZero h → 0 ≤ Λ f` | source |
| `f : PeriodicContinuousBall n h` in `hΛ` | source |
| `f.1 ∈ evalConeZero h` in `hΛ` | source |
| `PeriodicContinuousBall.carrier`: costs satisfying `IsPeriodicContinuousOnBall` | source |
| Subtype field: underlying cost function | ruled (plan.md section 14, The setting; proof sketch below) |
| Subtype field: proof of membership in the carrier | typing |
| `PeriodicContinuousBall.zero_mem'` | typing |
| `PeriodicContinuousBall.add_mem'` | typing |
| `PeriodicContinuousBall.smul_mem'` | typing |
| Scalar in `smul_mem'` | typing |
| Pair `q=(y,v)` in the gradient-cost expression | source |
| Proof `isPeriodicContinuousOnBall_grad_inner h hψ hψ_per` in the bundled conclusion | typing |
| `φ : ℝⁿ × ℝⁿ → ℝ` in `evalSet` and cone witnesses | ruled (plan.md section 14, The setting; proof sketch below) |
| `u : ℝⁿ → ℝ` in `evalSet` and cone witnesses | source |
| `IsPeriodicContinuousOnBall.continuity`: `ContinuousOn φ (univ ×ˢ closedBall 0 h)` | source |
| `IsPeriodicContinuousOnBall.periodicity`: each velocity slice is integer-periodic | standing |
| Velocity `v : ℝⁿ` in that periodicity condition | source |
| `v ∈ closedBall 0 h` in that condition | source |
| Lattice vector `k : Fin n → ℤ` in `IsPeriodic` | standing |
| Base point `x : ℝⁿ` in `IsPeriodic` | standing |
| Coordinate `i : Fin n` in the lattice vector | typing |
| `evalSet` conjunct: `Continuous u` | source |
| `evalSet` conjunct: `IsPeriodic u` | standing |
| `evalSet` conjunct: viscosity subsolution of `lam*u+Hφ ≤ 0` | source |
| Subsolution test point `y : ℝⁿ` | source |
| `y ∈ univ` in subsolution tests | typing |
| Superjet vector `q : ℝⁿ` | source |
| Membership `q ∈ frechetSuperdiffWithin univ u y` | source |
| Superjet tolerance `ε : ℝ` | standing |
| Superjet tolerance hypothesis `0 < ε` | standing |
| Nearby point in the eventual superjet inequality | standing |
| Velocity `v` under the `evalHamiltonian` supremum | source |
| Restriction `‖v‖ ≤ h` under that supremum | source |

## Source against note; note against Lean

Verdict: PASS

The three conclusions match the note and the challenge at `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:61`, `:73` and `:86`, with production declarations at `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:630`, `:646` and `:678`. The continuity fact is a lemma in production and a theorem in the challenge; its mathematical type is identical. The final subtype proof does not assume the desired annihilation; it only certifies that the gradient cost belongs to the functional's domain.

The source states the integral identity for every Radon measure in G₀′. The note explicitly states its linear-functional version and explains the specialization to integration; `docs/TRAN2021_PLAN.md:434` records this choice. Section 14 also allows the abstract functional form for this identified duality use, and the elementary proof below validates it independently. Neither continuity nor positivity on the entire function space is silently assumed for Λ. The conclusion follows from precisely the printed nonnegativity on G₀. This is a stronger algebraic statement with the source result as a specialization, not a claim that Riesz representation or the measure-based representation formulas have been formalized.

## Independent proof and witnesses

Because ψ is C² and periodic, its true gradient is continuous and periodic. Hence fψ(y,v)=v·Dψ(y) is continuous and periodic on every velocity strip, including h=0 or h<0 (the latter strip is empty). The continuity-only generalization to all h is therefore valid. In the other two targets h>0 ensures a nonempty velocity ball. At Dψ, every expression Dψ(y)·v−fψ(y,v) is zero, so H_{fψ}(y,Dψ)=0. Thus ψ witnesses membership of fψ in G₀, and −ψ witnesses membership of −fψ. The C¹ classical-to-viscosity implication uses actual differentiability here.

Apply hΛ to the two bundled costs. Linearity gives Λ(−fψ)=−Λ(fψ); the two nonnegative values force Λ(fψ)=0. These are all the properties used. Witnesses are explicitly ψ and −ψ, with no dependence on Λ and no auxiliary existential constant. For a Radon measure on the compact torus cylinder, every continuous cost is bounded and integrable (also with respect to total variation in the signed formulation); integration after restriction/descent is a real-linear functional. Membership in the source dual cone is exactly hΛ for this functional, so the claimed holonomy identity follows. This does not identify an arbitrary algebraic dual with an L¹ space.

The hypotheses are satisfiable with any smooth periodic ψ, h=1 and Λ=0. A nonzero example is the average of f(y,0) over a period cell. Every cone cost satisfies f(y,0)≥0: the Lipschitz witness u obeys its subsolution inequality a.e.; testing velocity zero gives this inequality a.e., and continuity extends it everywhere. Thus this averaging functional satisfies hΛ and sends the constant one to one. Taking ψ(y)=sin(2πy₁) for n≥1 makes the gradient cost nonzero, while evaluation at (0,e₁) gives 2π and does not satisfy hΛ. The assertion is consequently nontrivial and needs its nonnegativity premise.

## Definitions and bundle fields

Body verdict: PASS. `PeriodicContinuousBall` has carrier exactly `IsPeriodicContinuousOnBall`; its zero, addition and scalar-multiplication fields are explicit proofs of the elementary closure properties, not hidden assumptions. `evalSetZero` and `evalConeZero` are the cell subsolution set and its projection. All of their regularity and subsolution conjuncts are expanded in the binder table. The linear map contains only its function and linearity laws; zero/negation preservation are consequences, not unmentioned hypotheses.

Carrier verdict: PASS with the declared extension convention. A formal cost is a total function, regular only on the velocity strip. Restriction/descent gives exactly the source continuous torus-cylinder cost. Representative-independence verdict: PASS. Not only membership but also every Λ satisfying hΛ ignores values off the strip: if k vanishes on the strip, then both k and −k lie in G₀ with u=0, so hΛ forces Λ(k)=0. Hence changing a cost's off-strip extension cannot change Λ. Integer periodicity gives independence of the spatial representative. The subtype's proof field is irrelevant to its value.

Characterization verdict: PASS. `evalHamiltonian` is the source maximum on the positive compact ball; `IsStaticViscositySubsolution` tests the actual superjets on univ, with continuity supplied by the witness conditions. The target is the source proof's two memberships plus its full annihilation consequence. Choice verdict: PASS. No arbitrary extension is chosen inside these definitions, no selected measure is needed, and no `Classical.choose` determines the answer. The gradient is never a junk derivative since ψ is C². The compact nonempty supremum is finite and attained, and the functional conclusion contains no potentially junk integral. The measure specialization separately has genuine integrability on a compact space.

The real-linear functional and periodic C² test functions have ordinary mathematical meanings. For n=0 the gradient cost is zero as it should be; h=0 and h<0 occur only in the harmless regularity lemma, not in a purported nonempty-control holonomy assertion. These details preserve the source scope while exposing the useful algebraic form.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
