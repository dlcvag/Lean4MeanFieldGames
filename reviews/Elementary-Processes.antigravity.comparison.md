Verdict: PASS
Rechecked on 19 December 2026; the Lean definitions are unchanged, and the vault note now explicitly documents the per-generator `0` fallback for non-finite `P` (with the `ℕ` counting-measure example) and the non-s-finite `P` degeneracy.

## Source & Premises Reconstruction

The source is B. Øksendal, *Stochastic Differential Equations* (6th edition, 2003 / 6th corrected printing 2013; `MR2001996`), Section 3.1, printed pp. 23 and 26:
- Elementary process (3.1.9, p. 26): A function $\varphi \in \mathcal{V}(S, T)$ is elementary if it has the form
  $$\varphi(t, \omega) = \sum_j e_j(\omega)\,\chi_{[t_j, t_{j+1})}(t),$$
  where each $e_j$ is $\mathcal{F}_{t_j}$-measurable (and in Lemma 3.1.5, bounded), with $S = t_0 \le t_1 \le \cdots \le t_n = T$ (cf. (3.1.8) on p. 23).
- Elementary integral (3.1.10, p. 26):
  $$\int_S^T \varphi(t, \omega)\,dB_t(\omega) = \sum_{j \ge 0} e_j(\omega)\,[B_{t_{j+1}} - B_{t_j}](\omega).$$
- Closure in $L^2(dt \otimes P)$: Used to define the Itô integral in Definition 3.1.6 (p. 29) as the limit along approximating elementary sequences.

## Comparison: Vault Note vs. Lean Declarations

In `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`, `vault/AnalysisBase/Stochastic/Elementary-Processes.md` documents all 16 declarations:
- `ElementaryGen (ℱ : Filtration ℝ≥0 mΩ) (S T : ℝ≥0)` with constructor `.mk` and fields `a`, `b`, `e`, `le_a`, `a_le_b`, `b_le`, `measurable_e`, `bounded_e`.
- `ElementaryGen.process`, `ElementaryGen.toLp`, `ElementaryGen.integral`.
- `elementaryEmbedding ℱ P S T : (ElementaryGen ℱ S T →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 ((timeVolume S T).prod P)`.
- `elementaryIntegral B ℱ P S T : (ElementaryGen ℱ S T →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P`.
- `elementaryClosure ℱ P S T : Submodule ℝ (Lp ℝ 2 ((timeVolume S T).prod P)) := (LinearMap.range (elementaryEmbedding ℱ P S T)).topologicalClosure`.

All match the vault note and Øksendal (3.1.9)–(3.1.10) under ruling ST2.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}` | source | Measurable sample space $(\Omega, \mathcal{F})$ of Section 3.1. |
| `(ℱ : Filtration ℝ≥0 mΩ)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST2) | Parameterized filtration covering Definition 3.1.2 and Section 3.3. |
| `(S T : ℝ≥0)` | source | Interval endpoints $S, T \ge 0$ of Section 3.1. |
| `(B : ℝ≥0 → Ω → ℝ)` (in `.integral`, `elementaryIntegral`) | source | Real driving process $B$ in (3.1.10). |
| `(P : Measure Ω)` (in `.toLp`, `.integral`, `elementaryEmbedding`, `elementaryIntegral`, `elementaryClosure`) | source | Measure $P$ defining $L^2(P)$ and $L^2(dt \otimes P)$. |
| `a : ℝ≥0`, `b : ℝ≥0` (in `ElementaryGen`) | source | Interval endpoints $[a, b)$ in (3.1.9). |
| `e : Ω → ℝ` (in `ElementaryGen`) | source | Coefficient random variable $e_j$ in (3.1.9). |
| `le_a : S ≤ a`, `a_le_b : a ≤ b`, `b_le : b ≤ T` (in `ElementaryGen`) | source | Partition ordering $S \le a \le b \le T$ inside $[S, T]$. |
| `measurable_e : Measurable[ℱ a] e` (in `ElementaryGen`) | source | Adaptedness requirement ($e_j$ is $\mathcal{F}_{t_j}$-measurable) of (3.1.9). |
| `bounded_e : ∃ C, ∀ ω, \lvert e ω \rvert ≤ C` (in `ElementaryGen`) | source | Boundedness assumption of Lemma 3.1.5 (p. 26); yields the same $L^2$-closure as unbounded elementary processes by Step 3 truncation. |

*(The constructor `ElementaryGen.mk` takes the eight fields above directly, and the eight projections `a`, `b`, `e`, `le_a`, `a_le_b`, `b_le`, `measurable_e`, `bounded_e` take a single `(g : ElementaryGen ℱ S T)` binder. The linear maps `elementaryEmbedding` and `elementaryIntegral` use `Finsupp.linearCombination ℝ` over formal finite linear combinations `ElementaryGen ℱ S T →₀ ℝ`.)*

## Definition Verdicts

1. **Body:** `ElementaryGen.process` equals `(Set.Ico g.a g.b).indicator 1 t * g.e ω`, matching (3.1.9). `ElementaryGen.toLp` and `ElementaryGen.integral` wrap `process` and `e (B b - B a)` via `MemLp.toLp`. `elementaryEmbedding` and `elementaryIntegral` extend linearly by `Finsupp.linearCombination`, and `elementaryClosure` is the topological closure of the range of `elementaryEmbedding`.
2. **Carrier or type:** `ElementaryGen ℱ S T : Type u_1`, `elementaryEmbedding : (ElementaryGen ℱ S T →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 ((timeVolume S T).prod P)`, `elementaryIntegral : (ElementaryGen ℱ S T →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P`, `elementaryClosure : Submodule ℝ (Lp ℝ 2 ((timeVolume S T).prod P))`.
3. **Well-definedness independently of representatives:** `elementaryEmbedding` and `elementaryIntegral` are defined on formal combinations `ElementaryGen ℱ S T →₀ ℝ` (overlapping intervals allowed). When every generator is square integrable and has a square integrable integral (in particular, finite `P` and filtered pre-Brownian `B`), refinement onto a common disjoint partition and additivity of $B_b - B_a$ show that two combinations representing the same $L^2(dt \otimes P)$ class have the same integral (`Elementary-Ito-Isometry`). Otherwise, because each generator's `0` fallback is decided individually, both maps can depend on the formal decomposition (as the vault note illustrates on `Ω = ℕ` with counting measure, `B_t = t`, and `g₁ - g₂` vs. `g₃`).
4. **Characterization vs. consistency:** Finite linear combinations of overlapping bounded generators span the exact same subspace of $L^2(dt \otimes P)$ as bounded step functions over disjoint partitions (by taking the common refinement of endpoints), and have the exact same $L^2$-closure as all elementary processes in (3.1.9) (by Step 3 truncation).
5. **Dependence on arbitrary choices / junk values:** Uses `Classical` decidability in `ElementaryGen.toLp` and `ElementaryGen.integral`, returning junk `0` per generator if that generator fails to be `MemLp 2` (which does not happen for finite `P` and pre-Brownian `B`, since `g.e` is bounded and `B b - B a` is Gaussian). Additionally, for non-s-finite `P`, Mathlib's `Measure.prod` is the zero measure, so `L²(dt ⊗ P)` is the zero space and `elementaryEmbedding` is `0` (documented in the note's Statement and Fidelity sections). No `Classical.choose`.

## Mechanical Warnings

`mfg.py coherence` reports no warnings for `Elementary-Processes`.
