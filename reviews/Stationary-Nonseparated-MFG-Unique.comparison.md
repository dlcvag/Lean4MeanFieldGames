# Fidelity comparison: Stationary-Nonseparated-MFG-Unique

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Problem 1 (label `prob.smfg`), strong-solution definition (`def:strong`), and Assumption `onH.monotone`. The bibliography key `ferreiraSolvingMeanFieldGames2025` points to this paper (publication metadata now says 2026). On the unit torus, for given H(x,p,m) and V(x), the printed problem is discounted: -u-H(x,Du,m)+V=0 and m-div(m D_pH)-1=0. Strong solutions have m≥0, m∈L¹, u∈W¹,¹, integrable flux, HJ inequality everywhere a.e. with equality on {m>0}, and the transport identity for every smooth periodic test. H is measurable in x and differentiable in p at positive m, with specified extensions at m=0. The standing monotonicity inequality quantifies over a.e. x and all pairs (p₁,m₁),(p₂,m₂) with positive m. It is non-strict. The introduction explicitly says uniqueness is not pursued. Thus there is no printed ergodic uniqueness theorem here to transcribe; any such result needs independent justification and transparent project-lemma status.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Finite-dimensional torus. |
| γ | excess | Unrestricted real discount, beyond the printed discounted problem. |
| ν | excess | Unrestricted viscosity; the cited FGU problem is first-order. |
| H | source | Non-separated Hamiltonian data. |
| DpH | excess | An independent map, not required to be the momentum derivative of H. |
| V | source | Fixed common potential. |
| G | excess | Arbitrary common source, whereas FGU has 1. |
| u₁ | source | First value function. |
| u₂ | source | Second value function. |
| m₁ | source | First density. |
| m₂ | source | Second density. |
| lam₁ | excess | Free ergodic shift absent from the cited discounted source problem. |
| lam₂ | excess | Second free ergodic shift. |
| hu₁_per | standing | Torus periodicity. |
| hu₂_per | standing | Torus periodicity. |
| hm₁_per | standing | Torus periodicity. |
| hm₂_per | standing | Torus periodicity. |
| hu₁_reg | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hu₂_reg | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hm₁_cont | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hm₂_cont | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hm₁_pos | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hm₂_pos | excess | Restriction to classical positive data not disclosed as proving less than the cited Sobolev strong-solution result, as required by the 22 November decision. |
| hG_cont | excess | Additional global/all-input composition hypothesis, not the source a.e.-in-x positive-density assumptions. |
| hH_per | excess | Additional global/all-input composition hypothesis, not the source a.e.-in-x positive-density assumptions. |
| hDpH_per | excess | Additional global/all-input composition hypothesis, not the source a.e.-in-x positive-density assumptions. |
| hH_cont | excess | Additional global/all-input composition hypothesis, not the source a.e.-in-x positive-density assumptions. |
| hDpH_cont | excess | Additional global/all-input composition hypothesis, not the source a.e.-in-x positive-density assumptions. |
| hLL | source | Non-strict pointwise monotonicity; note the source only requires a.e. x. |
| hLL_strict | excess | Global strict joint monotonicity, beyond FGU non-strict Assumption onH.monotone. |
| hlam_mass | excess | Additional shift/mass cancellation condition, absent from FGU. |
| hHJB₁ | excess | Generalized signed-parameter equality, not the FGU inequality/complementarity definition. |
| hHJB₂ | excess | Second generalized equality. |
| hFP₁ | excess | Generalized source/diffusion C²-test equation. |
| hFP₂ | excess | Second generalized equation. |
| u in hH_per | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| m in hH_per | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| u in hDpH_per | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| m in hDpH_per | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| u in hH_cont | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| m in hH_cont | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| u in hDpH_cont | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| m in hDpH_cont | excess | Universally quantifies every input, even zero/negative densities, instead of admissible positive source states. |
| IsPeriodic u in hH_per | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| IsPeriodic m in hH_per | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| IsPeriodic u in hDpH_per | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| IsPeriodic m in hDpH_per | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| ContDiff 2 u in hH_cont | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| Continuous m in hH_cont | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| ContDiff 2 u in hDpH_cont | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| Continuous m in hDpH_cont | typing | Antecedent identifying the input class in the stronger composition condition; substantive extra scope is recorded in that condition. |
| x in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| p₁ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| p₂ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| m₁ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| m₂ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| 0<m₁ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| 0<m₂ in hLL | source | Expanded IsLasryLionsMonotone quantifier/antecedent from the positive-density monotonicity condition. |
| x in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| p₁ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| p₂ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| r₁ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| r₂ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| 0<r₁ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| 0<r₂ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| r₁≠r₂ or p₁≠p₂ in hLL_strict | excess | Expanded strict global hypothesis; not an assumption in the cited general theorem. |
| φ in hFP₁ | source | Arbitrary periodic test. |
| φ in hFP₂ | source | Arbitrary periodic test. |
| IsPeriodic φ in each hFP | standing | Periodic boundary convention. |
| ContDiff 2 φ in each hFP | excess | Tests quantified at C² instead of the printed C∞ strong-solution definition. |
| i in hDpH_per | typing | Coordinate of drift. |
| i in hDpH_cont | typing | Coordinate of drift. |
| k in IsPeriodic | standing | Every integer translation. |
| x in IsPeriodic | standing | Every point. |
| x in HJB/positivity hypotheses | typing | Spatial evaluation variable; the global assumptions are classified above. |
| i in finite sums | typing | Coordinate summation. |
| x in integrals | typing | Cell integration variable. |

## Comparison and checks

Verdict: FAIL

The note and implementation agree literally, but this is neither a transcription of the cited FGU result nor a faithful Hamiltonian MFG uniqueness statement. FGU explicitly does not pursue uniqueness. Its discounted first-order Sobolev solution concept and non-strict a.e. monotonicity differ from the global classical/positive and strictly monotone hypotheses here. In particular, the theorem's universal composition continuity for all real density inputs even excludes the literal rational formula at m=-1. The note has neither the project-lemma tag nor a clear no-printed-source declaration, and does not explain that it proves less regularity coverage than the source strong-solution assertion.

More seriously, DpH is entirely independent of H. IsLasryLionsMonotone imposes only the displayed inequality and does not contain a derivative field. Concrete counterexample to the intended Hamiltonian interpretation: in dimension one set H(p,r)=p²/2-r and DpH(p,r)=p+r/(1+r²). Both are globally smooth in all real inputs, but DpH(p,1)=p+1/2 differs from ∂pH=p. Nevertheless their joint Lasry–Lions map A(r,p)=(-H(p,r),r DpH(p,r)) is strictly monotone for r>0. The symmetric Jacobian has diagonal entries 1,r and off-diagonal r/(1+r²)², with determinant r-r²/(1+r²)^4>0. Integrating this positive quadratic form along the segment joining distinct positive-density states proves hLL_strict, and hence hLL. Let u₁=u₂=0, m₁=m₂=1, γ=1, ν=0, lam₁=lam₂=0, V=-1 and G=1. Every remaining hypothesis holds: the composed drift is the constant 1/2 and its integral against a periodic derivative is zero. The formal theorem admits these data as an MFG for H even though its drift is not H's momentum derivative. This does not refute the valid algebraic uniqueness implication; it refutes the claimed characterization of the source's MFG class.

Independent proof of the literal implication: cross-test both weak FP equations with u₁-u₂ and subtract the HJ equations weighted by m₁-m₂. Discount, common source and diffusion terms cancel; hlam_mass cancels the ergodic term. The integral of the joint Lasry–Lions expression is zero. It is continuous, periodic and nonnegative, so it vanishes everywhere on the torus. Strictness forces equality of density and gradient pointwise. This argument uses no derivative relation between H and DpH; that explains precisely why the proof can succeed despite the fidelity gap. For an actual Hamiltonian example take DpH=p and H=p²/2-r with the same constant data.

Definition verdicts: IsLasryLionsMonotone's body/carrier pass as a predicate on a supplied pair of maps, but its characterization as a condition on a Hamiltonian and its derivative FAILS without a separate derivative witness. It has arguments and is not a zero-argument Prop. spatialGrad and spatialLaplacian have the standard coordinate bodies and correctly characterize classical derivatives here because both uᵢ are C². IsPeriodic and euclideanCell have the correct lattice and cell meanings. There are no hidden structure fields beyond the explicitly expanded predicate; no representative or choice dependence occurs.

Junk/vacuity: all integrands are continuous on the closed unit cell using the supplied hypotheses, so the zero integral is not an integrability fallback; all derivatives of uᵢ and test functions are genuine. The conclusion intentionally states only equality of gradients, not equality of u or the shifts. Indeed when γ=0 adding a constant to u changes neither equation, and even for γ≠0 it can be compensated by lam. No uniform constants or existential output witnesses are asserted. The literal theorem is useful as an abstract pairing lemma, but its broad parameters, artificial all-input composition conditions and missing Hamiltonian derivative relation require a transparent project-lemma reformulation or a corrected source-aligned contract. The known compact-support, L∞ duality, vector-target and L¹ compactness traps do not enter.

## Mechanical evidence and limits

The read-only command `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. There was no warning for this statement, including no zero-argument Prop warning. Five task-status warnings concerned other FGU/GPSM paper notes; the aggregate 388 undocumented upstream declarations was not statement-specific. I inspected the relevant local definition bodies; silence from this check is not a fidelity proof. No build, audit-recording command, approval or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/Uniqueness/StationaryDensity.lean`. No challenge is attached.

## Inspected Lean signature

```lean
theorem stationary_nonseparated_mfg_unique {d : ℕ}
    (γ ν : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hG_cont : Continuous G)
    (hH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), IsPeriodic u → IsPeriodic m →
      IsPeriodic (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      IsPeriodic u → IsPeriodic m → IsPeriodic (fun x => DpH x (spatialGrad u x) (m x) i))
    (hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m →
      Continuous (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i))
    (hLL : IsLasryLionsMonotone H DpH)
    (hLL_strict : ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ → (r₁ ≠ r₂ ∨ p₁ ≠ p₂) →
      0 < (-H x p₁ r₁ + H x p₂ r₂) * (r₁ - r₂) +
        ∑ i : Fin d, (r₁ * DpH x p₁ r₁ i - r₂ * DpH x p₂ r₂ i) * (p₁ i - p₂ i))
    (hlam_mass : (lam₁ - lam₂) *
      ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0)
    (hHJB₁ : ∀ x,
      γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x,
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x)
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0) :
    m₁ = m₂ ∧ spatialGrad u₁ = spatialGrad u₂
```

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.
