# Audit comparison: `BD-Trace-Theorem`

Verdict: PASS

Revised on 10 December 2026 after commit `70befa033` strengthened `AnalysisBase.BoundedVariation.bd_trace_theorem` under owner's ruling R23 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`) by adding surjectivity onto $L^1(\partial\Omega, \mathcal{H}^n)$, strengthening boundary agreement from `ContDiff ℝ 1 u` to `ContinuousOn u (closure Ω)`, and linking `[[Bounded-Variation]]` in the note.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Section 1.1 (assumption (1.1), p. 9) and Section 1.2, Theorem 1.1, pp. 10–12, equations (1.5), (1.6), and (1.15); plus strict-convergence continuity (Anzellotti and Giaquinta, 1980, noted in Fidelity as an additional conclusion not in `literature/`).
- **Premises in source:**
  - Spatial dimension $N \ge 1$ (Section 1.1, p. 9: "valid for any dimension").
  - Bounded open set $\Omega \subseteq \mathbb{R}^N$ with $C^1$ boundary $\Gamma = \partial\Omega$ locally on one side of $\Omega$ (assumption (1.1), p. 9); generalized here to a Lipschitz boundary (`HasLipschitzBoundary Ω`).
  - Outer unit normal $\nu$ on $\Gamma$ and surface measure $\mathcal{H}^{N-1}$ on $\Gamma$.
- **Conclusion in source:** There exists a unique continuous linear trace operator $\gamma_0 : BD(\Omega) \to L^1(\Gamma)^N$ onto $L^1(\Gamma)^N$ such that:
  1. $\gamma_0(u) \in L^1(\Gamma)^N$ and $\|\gamma_0(u)\|_{L^1(\Gamma)^N} \le C(\Omega) \|u\|_{BD(\Omega)}$ for every $u \in BD(\Omega)$ (1.15);
  2. $\gamma_0$ is surjective onto $L^1(\Gamma)^N$ (Theorem 1.1, p. 10, proved on p. 12 via Gagliardo's $W^{1,1}$ trace theorem);
  3. $\gamma_0(u) = u|_\Gamma$ for every $u \in BD(\Omega) \cap C^0(\overline{\Omega})^N$ (1.5);
  4. Generalized Green's formula (1.6), divided by $2$: for every $i, j$ and $\varphi \in C^1(\overline{\Omega})$,
     $$\int_\Omega \frac{u_i \partial_j \varphi + u_j \partial_i \varphi}{2}\,dx + \int_\Omega \varphi\,d\varepsilon_{ij}(u) = \int_\Gamma \varphi\,\frac{(\gamma_0 u)_i \nu_j + (\gamma_0 u)_j \nu_i}{2}\,d\Gamma;$$
  5. Continuity of $\gamma_0$ for strict convergence in $BD(\Omega)$ (strengthening beyond Temam–Strang).

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bd_trace_theorem` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:56`, using `MemBD`, `bdNorm`, `deformationVariation`, and `HasBDDerivative` (`lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`), `HasLipschitzBoundary` / `LipschitzChart` (`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`), `IsOuterUnitNormal` (`lean/AnalysisBase/Spec/Domains/OuterNormal.lean`), and `boundaryMeasure` (`lean/AnalysisBase/Spec/Sobolev/LipschitzTrace.lean`):

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient Euclidean dimension $N = n + 1 \ge 1$ matching Temam–Strang Section 1.1 ("valid for any dimension") and `HasLipschitzBoundary`. |
| `{Ω : Set (E (n + 1))}` | `source` | Bounded open domain $\Omega \subseteq \mathbb{R}^{n+1}$ in Temam–Strang Theorem 1.1. |
| `(hΩ : IsOpen Ω)` | `source` | Openness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hb : Bornology.IsBounded Ω)` | `source` | Boundedness of $\Omega$ in Temam–Strang Section 1.1. |
| `(hL : HasLipschitzBoundary Ω)` | `ruled (plan.md, section 14)` | Lipschitz boundary regularity (strictly weaker than Temam–Strang's $C^1$ boundary in (1.1), hence a strictly stronger theorem; each `LipschitzChart` contains only `motion`, `graph`, `lip`, `radius`, `lipschitz`, `radius_pos` with `Fits`, with no hidden excess hypotheses). Proof sketch for the generalization is given below. |
| `{ν : E (n + 1) → E (n + 1)}` | `source` | Outward unit normal field $\nu$ on $\partial\Omega$ in Temam–Strang (1.6). |
| `(hν : IsOuterUnitNormal Ω ν)` | `source` | Divergence-theorem characterization of the outward unit normal (`Measurable ν`, `‖ν x‖ = 1` a.e. for `boundaryMeasure Ω`, and `∫_Ω div φ = ∫_∂Ω ⟪φ, ν⟫` for all `φ ∈ C_c^1`; existence is proved on bounded Lipschitz domains in `Lipschitz-Outer-Normal-Existence`). |

## Proof sketch for the Lipschitz-boundary generalization (`plan.md`, section 14)

- If $\Omega = \varnothing$, `boundaryMeasure ∅ = 0` and `γ u = 0` satisfies all six conjuncts trivially.
- If $n = 0$ ($N = 1$), `surfaceHausdorff 0 = Measure.count`, and a bounded open set with `HasLipschitzBoundary` is a finite union of disjoint bounded open intervals $(a_m, b_m)$ with disjoint closures, with $\nu(b_m) = +1$, $\nu(a_m) = -1$. Every $u \in BD(\Omega) = BV(\Omega)$ has one-sided limits $u(a_m^+), u(b_m^-)$, giving boundedness, surjectivity (by piecewise-linear interpolation), agreement for `ContinuousOn u (closure Ω)`, the 1D integration-by-parts formula, and continuity under strict $BV$ convergence.
- If $n \ge 1$ ($N \ge 2$), compactness of `frontier Ω` yields a finite cover by `LipschitzChart` balls where $\Omega$ is locally the strict epigraph $x_1 > \varphi(x')$ of a globally $L$-Lipschitz function $\varphi$. Any unit vector $\alpha$ with $\alpha_1 > L|\alpha'|$ is uniformly transversal to the graph ($\alpha \cdot (-\nu) \ge \rho_1 > 0$ $\mathcal{H}^n$-a.e.), so Temam–Strang's Lemma 1.1 and Theorem 1.1 (bounded trace, agreement on $BD(\Omega) \cap C(\overline{\Omega})^{n+1}$, and symmetrized Gauss–Green formula (1.6)) extend to Lipschitz boundaries. Surjectivity onto $L^1(\partial\Omega, \mathcal{H}^n)$ holds because $W^{1,1}(\Omega)^{n+1} \subseteq BD(\Omega)$ and Gagliardo's $W^{1,1}$ trace theorem is surjective on bounded Lipschitz domains. Continuity under strict convergence follows on each chart because strict convergence prevents $|\varepsilon(u_k)|$ mass from concentrating in the boundary strip $\Omega \setminus \Omega_\eta$ as $\eta \to 0$.

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.bd_trace_theorem` in `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean:56` matches the Statement and Fidelity sections of `vault/AnalysisBase/BoundedVariation/BD-Trace-Theorem.md` verbatim.
- **Constants and witnesses:** The trace map `γ` depends only on `(n, Ω, ν)`. Inside the boundedness conjunct, `∃ C : ℝ≥0` is quantified outside `∀ u, MemBD Ω u → ...`, so `C` depends only on `(n, Ω, ν)` and not on `u`.
- **Conclusion strength (ruling R23):** Now includes surjectivity onto $L^1(\partial\Omega, \mathcal{H}^n)$ and agreement for all `u` with `MemBD Ω u` and `ContinuousOn u (closure Ω)`, matching Temam–Strang Theorem 1.1 and ruling R23 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`), plus the extra strict-convergence continuity conjunct. Although linearity and uniqueness of `γ` are not written as separate conjuncts, both follow $\mathcal{H}^n$-a.e. from the Gauss–Green formula (conjunct 5) by density of $C_c^1(\mathbb{R}^{n+1})$ in $C(\partial\Omega)$ and `‖ν‖ = 1` a.e. (since $w_i \nu_j + w_j \nu_i = 0$ for all $i, j$ implies $w \cdot \nu = 0$ and then $w = 0$).
- **Vacuity and junk values:** Non-vacuous once `IsOuterUnitNormal Ω ν` is inhabited (proved on bounded Lipschitz domains). In the Gauss–Green formula, `HasBDDerivative Ω u ε` ensures `Integrable u (volume.restrict Ω)`, `(ε i j).variation univ < ⊤`, and `(ε i j).variation Ωᶜ = 0` (so `∫ᵛ x, φ x ∂• ε i j` integrates only over $\Omega$); `φ ∈ C_c^1` ensures `coordDeriv φ` is genuine and bounded and `φ` is `(ε i j)`-integrable; and `Integrable (γ u) (boundaryMeasure Ω)` (implied via `MemBD Ω u` from `HasBDDerivative`) together with `Measurable ν` and `‖ν‖ = 1` a.e. ensures the boundary integrand is integrable. The sign of the measure term matches `HasBDDerivative` (`∫_Ω (u_i ∂_j φ + u_j ∂_i φ)/2 = -∫ φ dε_{ij}` for $\varphi \in C_c^\infty(\Omega)$) and the outward normal convention of `IsOuterUnitNormal`.
- **Coherence warnings:** `mfg.py coherence` now reports `coherence: 1097 notes, 0 problems` (the previously flagged missing link to `Bounded-Variation` is resolved; there are no argumentless `Prop`s or mathematical fidelity warnings in the closure).

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes Temam–Strang (1980), Theorem 1.1 (including surjectivity and agreement on $BD(\Omega) \cap C(\overline{\Omega})^{n+1}$ per ruling R23) together with strict-convergence continuity, validly generalized to bounded Lipschitz domains under `plan.md` section 14, with no excess hypotheses.
