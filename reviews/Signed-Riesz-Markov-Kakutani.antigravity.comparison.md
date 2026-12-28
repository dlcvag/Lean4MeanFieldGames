# Fidelity audit: `Signed-Riesz-Markov-Kakutani`

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Signed-Riesz-Markov-Kakutani.md`
- **Lean:** `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani`
- **Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`
- **Fingerprint:** `ada3a2ea796586cde9892be5d51409d6f30f48faa4822e45a1dcf200316f7134`
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 3 December 2026; the statement is unchanged.

## 1. Premises first (from the source)

Source: G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley-Interscience, 1999 (`FollandRealAnalysis`), Chapter 7 ("Radon Measures"), Section 7.3 ("The Dual of $C_0(X)$"), Theorem 7.17 (p. 223).

- **Standing assumptions and conventions (Folland Chapter 7):**
  - $X$ is a locally compact Hausdorff (LCH) topological space equipped with its Borel $\sigma$-algebra $\mathcal{B}_X$.
  - $C_0(X)$ is the Banach space of continuous functions $X \to \mathbb{C}$ (or $X \to \mathbb{R}$ in the real-valued case) vanishing at infinity, equipped with the uniform norm $\|f\|_u = \sup_{x \in X} |f(x)|$. When $X = K$ is compact Hausdorff, $C_0(K) = C(K)$.
  - A positive Borel measure $\mu$ on $X$ is a *Radon measure* (Section 7.1) if it is finite on compact sets, outer regular on all Borel sets, and inner regular by compact sets on all open sets. By Proposition 7.5, every finite Radon measure is regular (inner regular by compact sets on all Borel sets as well).
  - A finite signed (or complex) Radon measure $\nu \in M(X)$ is a finite signed (or complex) Borel measure whose total variation $|\nu| = \nu^+ + \nu^-$ is a Radon measure.
- **Theorem 7.17 (Riesz Representation Theorem):**
  - **Premises:** $X$ is an LCH space with its Borel $\sigma$-algebra; $\ell \in C_0(X)^*$ is a continuous linear functional on $C_0(X)$ with the uniform norm.
  - **Quantifiers and conclusion:** For every $\ell \in C_0(X)^*$ (in the real-valued case, $\ell \in C_0(X, \mathbb{R})^*$), there exists a unique finite signed Radon measure $\nu \in M(X, \mathbb{R})$ (i.e. a finite signed Borel measure whose total variation $|\nu|$ is a Radon measure) such that for every $u \in C_0(X, \mathbb{R})$, $\ell(u) = \int_X u \, d\nu$. Moreover, $\|\ell\| = |\nu|(X)$ (the isometric isomorphism $M(X) \cong C_0(X)^*$).

## 2. Table of binders

Elaborated Lean statement:
```lean
AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani.{u_1} {K : Type u_1}
  [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ℓ : StrongDual ℝ C(K, ℝ)) :
  ∃! ν, ν.totalVariation.Regular ∧ ∀ (u : C(K, ℝ)), ℓ u = ∫ᵛ (x : K), u x ∂•ν
```

No project-defined structures or bundles appear in the statement; all types and predicates are from Mathlib.

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| `{K : Type u_1}` | `typing` | Ambient carrier type for the space $K$. |
| `[TopologicalSpace K]` | `source` | Topology on $K$ (Folland Theorem 7.17). |
| `[T2Space K]` | `source` | Hausdorff separation axiom (Folland Theorem 7.17). |
| `[CompactSpace K]` | `ruled` | Restricts Folland's locally compact Hausdorff $X$ to compact Hausdorff $K$ (where $C_0(K) = C(K)$). Permitted as a stepping stone by `plan.md` section 7 ("Restricted statements and project lemmas") and `docs/DUAL_PAIR_PLAN.md` (decision 2): the Statement names the compact restriction, is true as written, and the Fidelity section states Folland's full LCH theorem and the restriction. |
| `[MeasurableSpace K]` | `typing` | Measurable-space instance on $K$, fixed to the Borel $\sigma$-algebra by `[BorelSpace K]`. |
| `[BorelSpace K]` | `standing` | Standing convention of Folland Chapter 7: $K$ carries its Borel $\sigma$-algebra $\mathcal{B}_K$. |
| `(ℓ : StrongDual ℝ C(K, ℝ))` | `source` | Continuous $\mathbb{R}$-linear functional on $C(K, \mathbb{R})$ with the uniform norm (real-valued case of Folland Theorem 7.17; real scalars also follow `plan.md` section 14 "Target spaces: Real scalars come first"). |

## 3. Constants and witnesses

The unique witness $\nu : \mathrm{SignedMeasure}\ K$ depends on $K$ (with its topology and Borel $\sigma$-algebra) and on $\ell$. It is uniquely determined by $\ell$, matching the bijective correspondence $\ell \leftrightarrow \nu$ in Folland Theorem 7.17.

## 4. Source against note

- **Specialization:** Folland Theorem 7.17 is stated for a locally compact Hausdorff space $X$ and complex scalars (with the real case noted in Section 7.3). The note restricts to a compact Hausdorff space $K$ (where $C_0(K) = C(K)$) and real scalars, and places the norm identity $\|\ell\| = |\nu|(K)$ in the companion note `[[Signed-Riesz-Markov-Kakutani-Norm]]`, which is linked directly from the Statement.
- **Transparency:** Both restrictions (compact Hausdorff instead of LCH, real instead of complex scalars) are explicitly stated in the Statement and explained in the Fidelity section, satisfying `plan.md` section 7 ("Restricted statements and project lemmas") and section 14.
- **Regularity:** The note defines regularity of $|\nu|$ as finite on compact sets, outer regular on Borel sets, and inner regular by compact sets on open sets, matching both Folland's definition of a Radon measure (Section 7.1) and Mathlib's `Measure.Regular`. The note also explicitly states that uniqueness holds among signed measures with regular total variation and that the empty space is allowed.

## 5. Note against Lean

- **Quantifiers:** Universally quantified over compact Hausdorff Borel space $K$ and $\ell : \mathrm{StrongDual}\ \mathbb{R}\ C(K, \mathbb{R})$; concludes `∃! ν : SignedMeasure K, ν.totalVariation.Regular ∧ ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν`. Matches the Statement verbatim.
- **Uniform norm on $C(K, \mathbb{R})$:** For `[CompactSpace K]`, Mathlib equips `C(K, ℝ)` with `ContinuousMap.normedAddCommGroup` (the supremum norm), and `StrongDual ℝ C(K, ℝ)` is the continuous $\mathbb{R}$-linear dual with respect to this norm.
- **Finite signed Borel measure:** Mathlib's `SignedMeasure K` is `VectorMeasure K ℝ`, i.e., a countably additive $\mathbb{R}$-valued set function on the measurable sets of `K` with `ν ∅ = 0`. Since it takes values in `ℝ`, it is automatically finite.
- **Total variation and regularity:** `ν.totalVariation` is the Jordan total variation $\nu^+ + \nu^-$ (equal to `ν.variation`), and `ν.totalVariation.Regular` is Mathlib's `Measure.Regular`, which requires finiteness on compact sets, outer regularity on all sets, and inner regularity by compact sets on open sets.
- **Empty space:** When `K` is empty, `C(K, ℝ)` and `StrongDual ℝ C(K, ℝ)` and `SignedMeasure K` are all subsingletons (containing only `0`), `0.totalVariation = 0` is regular, and `0 = ∫ᵛ x, u x ∂•0`. The statement holds cleanly without `[Nonempty K]`.

## 6. Vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Any compact Hausdorff space $K$ (e.g. `Unit` or `Set.Icc (0 : ℝ) 1` with `BorelSpace`) and any $\ell \in C(K, \mathbb{R})^*$ (e.g. $\ell = 0$ or point evaluation at $x_0 \in K$) satisfy the hypotheses.
- **Junk values:** For every $u \in C(K, \mathbb{R})$ on compact $K$, $u$ is continuous (hence Borel measurable under `[BorelSpace K]`) and bounded; since `ν.variation = ν.totalVariation` is a finite measure, $u$ is integrable against `ν.variation`. Thus the vector-measure integral `∫ᵛ x, u x ∂•ν` never falls back to a default junk value `0`, and equals $\int u \, d\nu^+ - \int u \, d\nu^-$.
- **Definitions:** Only standard Mathlib definitions are used; none are project-defined `Spec/` definitions.
- **Readability:** Clean, minimal, idiomatic hypotheses; no metrizability or separability assumptions.
- **Weak targets:** Not a weak target; this is the full compact-Hausdorff real signed Riesz–Markov–Kakutani representation and uniqueness theorem (paired with the norm identity in `Signed-Riesz-Markov-Kakutani-Norm`).
- **Known traps:** Regularity of `ν.totalVariation` is properly included in the uniqueness predicate (necessary on non-metrizable compact Hausdorff spaces such as $[0, \omega_1]$). No compact-support, $(L^\infty)^*$, or non-integrability traps apply.

## 7. Mechanical warnings (`mfg.py coherence`)

Running `python3 tools/mfg.py coherence` reported 0 problems across 997 notes and no statement-closure warnings (such as 0-argument `Prop` definitions) for `Signed-Riesz-Markov-Kakutani`. The only warning mentioning this note is the expected pre-landing workflow notice: `warning: Signed-Riesz-Markov-Kakutani is proved, but task SIGNED-RIESZ-MARKOV-KAKUTANI is open`.
