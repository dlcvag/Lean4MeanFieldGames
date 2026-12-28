# Audit comparison: `BD-Compact-Embedding`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged. Since the earlier audit at `b9533ca3`, commit `70befa033` added the link to `[[Bounded-Variation]]` in the Statement section (resolving the coherence warning noted below) and updated the Proof idea; `AnalysisBase.BoundedVariation.bd_compact_embedding` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean` and the definitions in `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean` and `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean` are unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Section 1.1 (assumption (1.1) and Definition 1.1, p. 9) and Remark 2.4, p. 19 (citing Remark 2.3).
- **Premises in source:**
  - Spatial dimension $N \ge 1$ (Section 1.1, p. 9: "valid for any dimension").
  - A bounded open set $\Omega \subseteq \mathbb{R}^N$ with $C^1$ boundary locally on one side of $\Omega$ (assumption (1.1), p. 9); generalized here to a Lipschitz boundary (`HasLipschitzBoundary Ω`).
  - A sequence $(u_k)$ in $BD(\Omega)$ (Definition 1.1: $u_k \in L^1(\Omega)^N$ with each $\varepsilon_{ij}(u_k) \in M_1(\Omega)$) bounded in the BD norm $\|u_k\|_{L^1(\Omega)^N} + \sum_{i,j=1}^N \|\varepsilon_{ij}(u_k)\|_{M_1(\Omega)} \le C < \infty$.
- **Conclusion in source:** There exist a subsequence $(u_{k_m})$ and $v \in BD(\Omega)$ such that $\|u_{k_m} - v\|_{L^1(\Omega)^N} \to 0$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bd_compact_embedding` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:32`, using `MemBD`, `bdNorm`, `deformationVariation`, and `SymUnitTensorField` (`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`) and `HasLipschitzBoundary` / `LipschitzChart` (`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`):

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient Euclidean dimension $N = n + 1 \ge 1$ matching Temam–Strang Section 1.1 ("valid for any dimension") and `HasLipschitzBoundary`. |
| `{Ω : Set (E (n + 1))}` | `source` | Domain $\Omega \subseteq \mathbb{R}^{n+1}$ in Temam–Strang Remark 2.4. |
| `(hΩ : IsOpen Ω)` | `source` | Openness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hb : Bornology.IsBounded Ω)` | `source` | Boundedness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hL : HasLipschitzBoundary Ω)` | `ruled (plan.md, section 14)` | Lipschitz boundary regularity (strictly weaker than Temam–Strang's $C^1$ boundary in (1.1), hence a strictly stronger theorem; each `LipschitzChart` has only `motion`, `graph`, `lip`, `radius`, `lipschitz`, `radius_pos` with `Fits` — no hidden excess hypotheses). Proof sketch for the generalization is given below. |
| `{u : ℕ → E (n + 1) → E (n + 1)}` | `source` | Sequence of vector fields $(u_k)$ on $\Omega$. |
| `(hu : ∀ k, MemBD Ω (u k))` | `source` | Membership $u_k \in BD(\Omega)$ (`Integrable` on `volume.restrict Ω` and `deformationVariation Ω (u k) < ⊤`; also genuinely needed for `AEStronglyMeasurable`, which is not implied by `eLpNorm (u k) 1 < ⊤`). |
| `{C : ℝ≥0∞}`, `(hC : C < ⊤)` | `source` | Finite uniform upper bound $C < \infty$ on the BD norm. |
| `(hbd : ∀ k, bdNorm Ω (u k) ≤ C)` | `source` | Uniform BD-norm bound $\|u_k\|_{L^1(\Omega)} + |\varepsilon(u_k)|(\Omega) \le C$ (equivalent to Temam–Strang (1.4) up to dimension-dependent constants because the Frobenius norm on symmetric $N \times N$ matrices is equivalent to the $\ell^1$ entrywise norm). |

## Proof sketch for the Lipschitz-boundary generalization (`plan.md`, section 14)

- If $\Omega = \varnothing$, `volume.restrict ∅ = 0`, so $\varphi = \mathrm{id}$ and $v = 0$ satisfy the conclusion trivially.
- If $n = 0$ ($N = 1$), `SymUnitTensorField 1 Ω` consists of scalar `C^∞` functions with compact support in $\Omega$ and $|\Phi| \le 1$, so $BD(\Omega) = BV(\Omega)$ on $\mathbb{R}$. A bounded open subset of $\mathbb{R}$ with `HasLipschitzBoundary` is a finite union of pairwise-disjoint bounded open intervals with positive separation between closures (by compactness of `frontier Ω`), and on each bounded open interval a bounded sequence in $BV$ has an $L^1$-convergent subsequence with $BV$ limit (Helly selection / 1D BV compactness).
- If $n \ge 1$ ($N \ge 2$), compactness of `frontier Ω` yields a finite cover by `LipschitzChart` balls where $\Omega$ is locally the strict epigraph $x_1 > \varphi(x')$ of a globally Lipschitz function $\varphi$ with Lipschitz constant $L$. On each chart, the normal direction $e_1$ (and every direction in a small cone around $e_1$) is uniformly transversal to the graph, so the trace/extension argument of Temam–Strang Theorem 1.1 and Proposition 1.1 extends verbatim to Lipschitz boundaries: extending each $u_k$ by $0$ outside $\Omega$ yields a sequence $\tilde u_k$ supported in a fixed ball $B(0, R)$ and uniformly bounded in $BD(\mathbb{R}^{n+1})$. Using the fundamental solution $E$ of $\Delta + \nabla\operatorname{div}$ (Temam–Strang (2.1)–(2.5), whose first derivatives are homogeneous of degree $-n$, hence in $L^1_{\mathrm{loc}}(\mathbb{R}^{n+1})$), each $\tilde u_k$ is represented on $B(0, R)$ as a convolution of $\varepsilon(\tilde u_k)$ with an $L^1_{\mathrm{loc}}$ kernel, giving uniform $L^1$-translation equicontinuity. Fréchet–Kolmogorov then yields a subsequence converging strongly in $L^1(\Omega)$ to some $v \in L^1(\Omega)$, and lower semicontinuity of `deformationVariation` under $L^1(\Omega)$ convergence gives `MemBD Ω v`.

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.bd_compact_embedding` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:32` matches the Statement and Fidelity sections of `vault/AnalysisBase/BoundedVariation/BD-Compact-Embedding.md` verbatim.
- **Witnesses:** The strictly increasing subsequence `φ : ℕ → ℕ` and limit `v : E (n + 1) → E (n + 1)` with `MemBD Ω v` depend on the sequence `u` and domain `Ω`, matching Remark 2.4.
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $u_k = 0$, $C = 0$, $\varphi = \mathrm{id}$, $v = 0$. In `deformationVariation`, `Integrable (u k) (volume.restrict Ω)` and smooth compactly supported test tensors `Φ` ensure every Bochner integral is of an integrable function; `eLpNorm (u (φ k) - v) 1 (volume.restrict Ω)` is genuine since `u (φ k)` and `v` are integrable on `Ω`.
- **Coherence warnings:** `mfg.py coherence` now reports `coherence: 1097 notes, 0 problems` (the previously flagged missing link to `Bounded-Variation` is resolved; there are no argumentless `Prop`s or mathematical fidelity warnings in the closure).

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes the compact embedding $BD(\Omega) \hookrightarrow L^1(\Omega)$ from Temam–Strang (1980), Remark 2.4, validly generalized to bounded Lipschitz domains under `plan.md` section 14, with no excess hypotheses.
