# Fidelity audit: `Signed-Riesz-Markov-Kakutani-Norm`

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Signed-Riesz-Markov-Kakutani-Norm.md`
- **Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm`
- **Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`
- **Fingerprint:** `c521b5752709d7f604eedb08266e38e5293eb2dca9f38ddef973a06aac1ac28e`
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 3 December 2026; the statement is unchanged.

## 1. Premises first (from the source)

Source: G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley-Interscience, 1999 (`FollandRealAnalysis`), Chapter 7 ("Radon Measures"), Section 7.3 ("The Dual of $C_0(X)$"), Theorem 7.17 (p. 223), isometry assertion.

- **Standing assumptions and conventions (Folland Chapter 7):**
  - $X$ is a locally compact Hausdorff (LCH) topological space equipped with its Borel $\sigma$-algebra $\mathcal{B}_X$.
  - $C_0(X)$ is equipped with the uniform norm $\|f\|_u = \sup_{x \in X} |f(x)|$. When $X = K$ is compact Hausdorff, $C_0(K) = C(K)$.
  - $M(X)$ is the space of complex (or, in the real-valued case, finite signed) Radon measures on $X$ — finite signed Borel measures whose total variation $|\nu| = \nu^+ + \nu^-$ is a Radon measure (finite on compact sets, outer regular on all Borel sets, inner regular by compact sets on all open sets; for finite measures, equivalently regular on all Borel sets by Proposition 7.5).
  - The norm on $M(X)$ is the total variation mass $\|\nu\| = |\nu|(X)$.
- **Theorem 7.17 (isometry part):**
  - **Premises:** $X$ is an LCH space with its Borel $\sigma$-algebra; $\ell \in C_0(X)^*$ (in the real-valued case, $\ell \in C_0(X, \mathbb{R})^*$); $\nu \in M(X, \mathbb{R})$ is a finite signed Radon measure on $X$ such that $\ell(u) = \int_X u \, d\nu$ for all $u \in C_0(X, \mathbb{R})$.
  - **Quantifiers and conclusion:** Universally quantified over $X$ (specialized here to compact Hausdorff $K$), $\ell$, and $\nu$ satisfying the regularity and representation hypotheses; concludes $\|\ell\|_{C(K, \mathbb{R})^*} = |\nu|(K)$.

## 2. Table of binders

Elaborated Lean statement:
```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm.{u_1} {K : Type u_1}
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ℓ : StrongDual ℝ C(K, ℝ)) (ν : MeasureTheory.SignedMeasure K) (hreg : ν.totalVariation.Regular)
  (hν : ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν) : ‖ℓ‖ = ν.totalVariation.real Set.univ
```

No project-defined structures or bundles appear in the statement; all types and predicates are from Mathlib.

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| `{K : Type u_1}` | `typing` | Ambient carrier type for the space $K$. |
| `[TopologicalSpace K]` | `source` | Topology on $K$ (Folland Theorem 7.17). |
| `[T2Space K]` | `source` | Hausdorff separation axiom (Folland Theorem 7.17). |
| `[CompactSpace K]` | `ruled` | Restricts Folland's locally compact Hausdorff $X$ to compact Hausdorff $K$ (where $C_0(K) = C(K)$). Permitted as a stepping stone by `plan.md` section 7 ("Restricted statements and project lemmas") and `docs/DUAL_PAIR_PLAN.md` (decision 2): the Statement names the compact restriction, is true as written, and the Fidelity section states Folland's Theorem 7.17 and the compact/real specialization. |
| `[MeasurableSpace K]` | `typing` | Measurable-space instance on $K$, fixed to the Borel $\sigma$-algebra by `[BorelSpace K]`. |
| `[BorelSpace K]` | `standing` | Standing convention of Folland Chapter 7: $K$ carries its Borel $\sigma$-algebra $\mathcal{B}_K$. |
| `(ℓ : StrongDual ℝ C(K, ℝ))` | `source` | Continuous $\mathbb{R}$-linear functional on $C(K, \mathbb{R})$ with the uniform norm (real-valued case of Folland Theorem 7.17; real scalars also follow `plan.md` section 14 "Target spaces: Real scalars come first"). |
| `(ν : MeasureTheory.SignedMeasure K)` | `source` | Finite signed Borel measure on $K$ (Folland Theorem 7.17). |
| `(hreg : ν.totalVariation.Regular)` | `source` | Regularity of the total variation $|\nu|$ ($\nu \in M(K)$ is a finite signed Radon measure in Folland Theorem 7.17). Essential on non-metrizable compact Hausdorff spaces (e.g. on $[0, \omega_1]$ the difference of the Dieudonné measure and $\delta_{\omega_1}$ represents $\ell = 0$ but has $|\nu|(K) = 2$). |
| `(hν : ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν)` | `source` | Representation $\ell = I_\nu$ on $C(K, \mathbb{R})$ (Folland Theorem 7.17). |

## 3. Constants and witnesses

No existential witnesses or constants are introduced by the conclusion; it states the exact norm equality $\|\ell\| = |\nu|(K)$ for the given $\ell$ and $\nu$, matching the isometry part of Folland Theorem 7.17.

## 4. Source against note

- **Specialization:** Folland Theorem 7.17 states that $\nu \mapsto I_\nu$ is an isometric isomorphism $M(X) \to C_0(X)^*$ for locally compact Hausdorff $X$ and complex scalars (with the real case noted in Section 7.3). This note states the isometry identity $\|\ell\| = |\nu|(K)$ specialized to compact Hausdorff $K$ and real scalars, matching its companion `[[Signed-Riesz-Markov-Kakutani]]`.
- **Transparency:** The Statement names compact Hausdorff $K$ and real scalars $\mathbb{R}$, links to `[[Signed-Riesz-Markov-Kakutani]]` for regularity, and notes that empty $K$ is allowed (both sides $0$). The Fidelity section states the source (Folland Theorem 7.17), the specialization, and the necessity of regularity with the $[0, \omega_1]$ counterexample. This satisfies `plan.md` section 7 ("Restricted statements and project lemmas") and section 14.

## 5. Note against Lean

- **Quantifiers and hypotheses:** Universal over compact Hausdorff Borel space $K$, $\ell : \mathrm{StrongDual}\ \mathbb{R}\ C(K, \mathbb{R})$, $\nu : \mathrm{SignedMeasure}\ K$, `hreg : ν.totalVariation.Regular`, and `hν : ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν`. Matches the Statement verbatim.
- **Conclusion:** `‖ℓ‖ = ν.totalVariation.real Set.univ`, where `‖ℓ‖` is the operator norm on `StrongDual ℝ C(K, ℝ)` (with the uniform norm on `C(K, ℝ)`) and `ν.totalVariation.real Set.univ` is `(ν.totalVariation Set.univ).toReal = |\nu|(K)`.
- **Empty space:** When `K` is empty, `C(K, ℝ)` is a subsingleton with norm $0$, so `‖ℓ‖ = 0` and `ν.totalVariation.real Set.univ = 0`, matching the note.

## 6. Vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Any compact Hausdorff space $K$ (e.g. `Unit` or `Set.Icc (0 : ℝ) 1` with `BorelSpace`), $\nu = 0$ (or a Dirac mass $\delta_{x_0}$), and its representing functional $\ell$ satisfy all hypotheses.
- **Junk values:**
  - `∫ᵛ x, u x ∂•ν` never takes a default junk value `0`, because every $u \in C(K, \mathbb{R})$ on compact $K$ is bounded and Borel measurable and `ν.variation = ν.totalVariation` is a finite measure.
  - `ν.totalVariation.real Set.univ` (`ENNReal.toReal`) never hits the `⊤ ↦ 0` junk value, because every `SignedMeasure K` in Mathlib is finite (`IsFiniteMeasure ν.totalVariation`), so `ν.totalVariation Set.univ ≠ ⊤`.
- **Definitions:** Only standard Mathlib definitions are used; none are project-defined `Spec/` definitions.
- **Readability:** Clean, minimal, idiomatic hypotheses; no metrizability or separability assumptions.
- **Weak targets:** Not a weak target; together with `Signed-Riesz-Markov-Kakutani` it gives the full isometric isomorphism $C(K, \mathbb{R})^* \cong M(K, \mathbb{R})$ on compact Hausdorff spaces.
- **Known traps:** Regularity is properly assumed (essential for the lower bound $\|\ell\| \ge |\nu|(K)$ on non-metrizable compact Hausdorff spaces). No compact-support, $(L^\infty)^*$, or non-integrability traps apply.

## 7. Mechanical warnings (`mfg.py coherence`)

Running `python3 tools/mfg.py coherence` reported 0 problems across 997 notes and no statement-closure warnings (such as 0-argument `Prop` definitions) for `Signed-Riesz-Markov-Kakutani-Norm`. The only warning mentioning this note is the expected pre-landing workflow notice: `warning: Signed-Riesz-Markov-Kakutani-Norm is proved, but task SIGNED-RIESZ-MARKOV-KAKUTANI-NORM is open`.
