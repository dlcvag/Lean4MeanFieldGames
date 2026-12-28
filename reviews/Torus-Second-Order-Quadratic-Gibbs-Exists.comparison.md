# Fidelity comparison: Torus-Second-Order-Quadratic-Gibbs-Exists

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: GPV local PDF, §2.3, p. 16, (2.8). In the Euclidean Gaussian example the source sets m=μ exp(-u), which solves the FP equation, then solves the remaining scalar HJ equation and normalizes μ. On the unit torus and for arbitrary positive ν, the corresponding consequence is conditional: given smooth periodic u, set Z=∫exp(-u/ν), m=exp(-u/ν)/Z; one must still solve -νΔu+|∇u|²/2+V=g(m)+H̄ and fix ∫u=0. Positivity and compactness ensure Z>0. This reduction alone is not unconditional existence of u for every V or g. Any note entitled “exists” must disclose the remaining scalar solvability assumption. Witnesses m,H̄ may depend on u,ν,V,g.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Concrete finite-dimensional periodic setting. |
| ν | source | Diffusion coefficient in stationary system (6.1). |
| σ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proposed manufactured-family interpretation justified below, but required metadata are missing. Positive logarithmic coupling strength. |
| hν | source | Positive diffusion for the second-order ansatz. |
| hσ | standing | Strictly increasing logarithmic coupling regime. |
| ψ | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proposed manufactured-family interpretation justified below, but required metadata are missing. Arbitrary smooth seed, not a solution for a preassigned V. |
| hψ_smooth | standing | Smooth classical data convention. |
| hψ_per | standing | Periodic data convention. |
| u (let) | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proposed manufactured-family interpretation justified below, but required metadata are missing. Mean-zero shift of the prescribed seed. |
| Z (let) | source | Gibbs normalization from the exponential ansatz. |
| m (let) | source | Gibbs density from §2.3, generalized to viscosity ν. |
| Hbar (let) | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proposed manufactured-family interpretation justified below, but required metadata are missing. Constant σ log Z from the substitution. |
| V (let) | ruled | plan.md section 7, project-lemma decision of 22 November 2026; proposed manufactured-family interpretation justified below, but required metadata are missing. Output potential manufactured from ψ,ν,σ. |
| k in each IsPeriodic | standing | Every integer lattice translation. |
| x in each IsPeriodic | standing | Every spatial point. |
| x in positivity | source | Strictly positive density. |
| x in HJ conclusion | source | Pointwise stationary HJ equation. |
| x in FP conclusion | source | Pointwise stationary FP equation. |
| y in the normalizing integrals | typing | Cell integration variable. |
| y in differentiated flux | typing | Argument of the vector field. |

## Comparison and checks

Verdict: FAIL

The formula, all quantifiers and both PDEs pass the mathematical comparison with Lean. The implementation and challenge signatures match exactly. The note's Statement and summary honestly disclose that V is manufactured from ψ; it does not promise existence for a preassigned V. The remaining failure is source status: GPV §2.3 supplies a Euclidean Gaussian ansatz and §6.1 states the torus equations, but neither prints this arbitrary-periodic-seed manufactured-potential theorem. It is a project construction. Although the Fidelity section calls it “inverse (manufactured-potential)”, the front matter lacks project-lemma and does not expressly say that no source prints this theorem, as required by the section 7 decision of 22 November 2026. It can pass after that source-status repair; no mathematical weakening or additional hypothesis is suggested here.

Concrete counterexample to mistaking it for existence at a prescribed potential: let d=1, ν=σ=1 and ψ=0. The construction forces u=0,m=1,Z=1,Hbar=0 and V=0. If the problem data were instead a preassigned nonconstant V(x)=sin(2πx), those same witnesses fail the HJ equation, since its left side is sin(2πx) and its right side is zero. The audited Statement correctly makes V an output, so this is not a counterexample to the Lean implication; it demonstrates why a source's forward existence problem and this manufactured family cannot be conflated. There is no counterexample to the actual implication.

Independent proof: let a=∫ψ and Z=∫exp(-ψ/ν)>0. Then u=ψ-a and m=exp(-ψ/ν)/Z are smooth and periodic, with zero mean u and unit mass m. The chain rule gives ν∇m+m∇u=0, so -νΔm-div(m∇u)=0. For the manufactured V,
-νΔu+|∇u|²/2+V=-(σ/ν)ψ.
On the other side σ log m+σ log Z=-(σ/ν)ψ. Thus both equations are verified pointwise. This proof works in every finite dimension and establishes the specific family; it does not invert the nonlinear map ψ↦V. The positivity assumption σ>0 is not needed for the algebra, but it is the explicitly selected monotone-coupling regime and is disclosed in Fidelity; it is not a hidden coercivity condition.

Witness dependence: u,m,Z,Hbar,V all depend on ψ,ν,σ and d. In particular V is chosen after ψ and is not universally given before the solution. u's mean shift does not enter the exponential definition of m; it is absorbed into the proportionality constant when expressing m as C exp(-u/ν). The displayed Hbar=σ log Z has the correct sign even when ψ has nonzero mean. For constant ψ=c, Z=exp(-c/ν), u=0,m=1, V=Hbar=-σc/ν, providing a useful sign check.

Definitions and junk checks: IsPeriodic is precisely integer-lattice periodicity and euclideanCell is (0,1]^d with volume one. They are predicates/sets, not bundles. Gradient, the trace Laplacian and trace divergence are classical here because all fields differentiated are smooth. Their carriers and bodies pass, they characterize the intended operators, and no arbitrary representative or Classical.choose is involved. Compact-cell continuity ensures genuine integrals; ν>0 and the proved Z>0 prevent division fallbacks; m>0 and Z>0 make all logarithms meaningful. At d=0 the same constant-seed calculation applies. The example ψ=0,ν=σ=1 is nonvacuous. The result is a useful explicit test family rather than a weak substitute for general existence, provided its project-lemma status is recorded. No compact-support, L∞-dual, vector-space or L¹-weak-compactness trap appears.

## Mechanical evidence and limits

The read-only command `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. There was no warning for this statement, including no zero-argument Prop warning. Five task-status warnings concerned other FGU/GPSM paper notes; the aggregate 388 undocumented upstream declarations was not statement-specific. I inspected the relevant local definition bodies; silence from this check is not a fidelity proof. No build, audit-recording command, approval or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/LinearQuadratic/TorusQuadratic.lean`. Challenge: `Challenges/MFG/LinearQuadratic/TorusQuadratic.lean`; directly compared to the implementation.

## Inspected Lean signature

```lean
theorem torus_second_order_quadratic_gibbs_exists {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => ψ x - ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d, Real.exp (-ψ y / ν)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (-ψ x / ν)
    let Hbar : ℝ := σ * Real.log Z
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x =>
        ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient ψ) x).toLinearMap -
          (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 - (σ / ν) * ψ x
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      ContDiff ℝ ∞ V ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      AnalysisBase.Domains.IsPeriodic V ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + V x = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0)
```
