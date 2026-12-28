# Fidelity comparison: Hopf-Formula

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter3-HJ.tex:675–718`, theorem `thm: the Hopf formula`. H:Rⁿ→R is globally Lipschitz, independent of x. u₀ is bounded and globally Lipschitz and convex. u is the unique viscosity solution with initial trace u₀, Lipschitz on each finite time strip. For every x and T>0, u(x,T)=sup_z(x·z−u₀*(z)−TH(z))=sup_z inf_y(u₀(y)+(x−y)·z−TH(z)). The conjugate is extended real; only finite-conjugate z contribute. No convexity of H is required. A bounded convex function on all of Rⁿ is constant, an important consequence of the source's literal assumptions.

## Comparison and verdict

Verdict: PASS

`Challenges/PDEBase/HamiltonJacobi/HopfFormula.lean:45` matches the note’s explicitly generalized statement. It is stronger than the literal printed theorem: boundedness of u₀ is omitted, not silently inferred. The omission is documented in `paper_registry/misprints/Tran2021.md`, row 88, and finding `TRAN-THM-3-14-BOUNDED-CONVEX` in `paper_registry/Tran2021.toml:60`. That finding remains open and is not an owner approval. The justification here is the allowed useful Euclidean generalization of plan.md section 14, with the independent proof sketch below; the printed constant-data case remains a corollary. The identified use is the nonconstant convex Lipschitz initial data named in the note, for example ‖x‖.

Independent proof of the generalized statement: let g=u₀*. It is proper lower semicontinuous convex, and its effective domain lies in the closed C₀-ball. Set U(t,x)=sup_p(x·p−g(p)−tH(p)). Compactness and lower semicontinuity give maximizing momenta; the supremum is finite and Lipschitz in (t,x), since all these momenta and H on their ball are bounded. Fenchel–Moreau gives U(0,x)=u₀(x). U is a supremum of affine functions of (t,x), hence convex. At an upper smooth contact it is differentiable and the derivative is (−H(p),p) for an active momentum, so the subsolution equality holds. At a lower smooth contact its derivative (a,p) is a convex combination of the active pairs (−H(pᵢ),pᵢ). Their maximality gives

`g(p) + t H(p) ≥ Σ αᵢ (g(pᵢ) + t H(pᵢ))`.

Convexity gives `g(p) ≤ Σ αᵢ g(pᵢ)`. Since t>0, `H(p) ≥ Σ αᵢ H(pᵢ)`, hence `a+H(p) ≥ 0`: the supersolution inequality. Lipschitz comparison for globally Lipschitz H identifies the supplied solution u with U on every finite strip; it applies to Lipschitz data of linear growth. This proof uses no boundedness of u₀ and no convexity of H. It also avoids the source proof’s unsupported assertion that one can choose bounded subgradients of u₀* at every momentum in an entire ball.

Definitions and junk checks: body PASS, carrier PASS, representative independence PASS, characterization PASS, arbitrary-choice check PASS. The source explicitly restricts to Z in its proof at `chapter3-HJ.tex:712`. For every z in Z the conjugate’s range is nonempty (y=0) and bounded above; the corresponding infimum is nonempty and bounded below because `u₀(y)+(x−y)·z = x·z−(y·z−u₀(y))`. Thus neither real `iSup` nor `iInf` is a fallback zero. Z is nonempty by a subgradient of the finite convex u₀ at 0. The outer conclusions use `IsLUB`, not a potentially meaningless real supremum. Moving −TH(z) outside the inner infimum is legitimate. `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56,75,92` tests globally C¹ functions on open time strips, so the derivatives are genuine and the signs and time-first convention agree. Strip Lipschitz regularity includes the initial trace. There is no arbitrary chosen witness or integral.

There is no new uniform constant in the conclusion. Input CH and C₀ are separate bounds; the source’s common bound can be enlarged to cover both. Each strip bound may depend on its length and u. The conclusion holds simultaneously at all positive T and all x. The n=0 extension is the scalar ODE uₜ+H(0)=0 and the same formula. H=0, u₀(x)=‖x‖ and u(t,x)=‖x‖ give nonconstant nonvacuity. Both formulas, not just one inequality, are asserted. The known compact-support, duality, vector-target and L¹ compactness traps do not arise.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` and Euclidean inner product | standing |
| `H` | source |
| `CH : ℝ≥0` | source |
| `hH : LipschitzWith CH H` | source |
| `u₀` and its unrestricted values on all of ℝⁿ | ruled (plan.md section 14, useful Euclidean generalization; proof below) |
| `C₀ : ℝ≥0` | source |
| `hu₀ : LipschitzWith C₀ u₀` | source |
| `hu₀_cvx : ConvexOn ℝ univ u₀` | source |
| `u : ℝ × ℝⁿ → ℝ` | source |
| `hu_lip`: every positive strip length, some Lipschitz constant on the closed strip | source |
| `hu_sol`: every positive strip length, viscosity solution on its open strip | source |
| `IsViscositySolution` subsolution component | source |
| `IsViscositySolution` supersolution component | source |
| Each component’s arbitrary `C¹` test φ, interior time, spatial point and local touching inequality | source |
| Time-first product, Riesz conversion of the spatial functional to a vector | typing |
| `hu_init`: every x, u(0,x)=u₀(x) | source |
| `x : ℝⁿ` | source |
| `T : ℝ` | source |
| `hT : 0 < T` | source |
| Each conclusion’s value variable c and momentum witness z | source |
| `BddAbove` conjugate range, restricting z to the finite conjugate domain Z | source |
| Inner supremum/infimum variable y over all ℝⁿ | source |
| Both `IsLUB` conclusions | source |


## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
