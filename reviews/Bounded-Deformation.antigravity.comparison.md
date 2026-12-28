# Audit comparison: `Bounded-Deformation`

Verdict: PASS
Rechecked on 7 December 2026; the Lean definitions are unchanged and the note now explicitly documents the zero-on-nonintegrable convention for $P_\Phi(u)$.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Definition 1.1 and equations (1.1)–(1.4), p. 9.
- **Premises and definition in source:**
  - Open set $\Omega \subseteq \mathbb{R}^N$ (Temam–Strang assume bounded with $C^1$ boundary in (1.1) for the subsequent trace/embedding theorems; the definition of $BD(\Omega)$ itself works on any open $\Omega \subseteq \mathbb{R}^N$).
  - A vector field $u \in L^1(\Omega; \mathbb{R}^N)$ belongs to $BD(\Omega)$ iff its distributional symmetric gradient $\varepsilon_{ij}(u) = \frac{1}{2}(\partial_j u_i + \partial_i u_j)$ is a bounded Radon measure on $\Omega$ for all $1 \le i, j \le N$.
  - Equivalently, by duality against $C_c^\infty(\Omega; \mathrm{Sym}_N)$ with Frobenius norm $(\sum_{i,j} \Phi_{ij}^2)^{1/2} \le 1$, the total deformation $|\varepsilon(u)|(\Omega) = \sup_\Phi \int_\Omega \sum_{i,j} u_i \partial_j \Phi_{ij}\,dx$ is finite.
  - Norm: $\|u\|_{L^1(\Omega)} + |\varepsilon(u)|(\Omega)$ (equivalent to Temam–Strang (1.4), $\|u\|_{L^1} + \sum_{i,j} \|\varepsilon_{ij}(u)\|_{M_1(\Omega)}$, up to constants depending only on $N$).

## Binder table

Target declarations in `AnalysisBase.Spec.BoundedVariation.Deformation`:
`SymUnitTensorField` (and its constructor/projections), `deformationVariation`, `MemBD`, `bdNorm`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (all declarations) | `source` | Euclidean dimension $N$ of $\mathbb{R}^N$ (generalized to include $d = 0$ under `plan.md` section 14; at $d = 0$ sums are empty and $|\varepsilon(u)|(\Omega) = 0$). |
| `Ω : Set (E d)` (all declarations) | `ruled` | Domain $\Omega \subseteq \mathbb{R}^d$; omits Temam–Strang's boundedness/$C^1$-boundary and openness from the definition itself, leaving them to theorems that need them (as in `MemBV` and `plan.md` section 14). |
| `val : Fin d → Fin d → E d → ℝ` (field of `SymUnitTensorField`) | `source` | Components $\Phi_{ij}$ of the symmetric matrix test field $\Phi$. |
| `smooth : ∀ i j, ContDiff ℝ ∞ (val i j)` (field of `SymUnitTensorField`) | `source` | Smoothness $\Phi_{ij} \in C^\infty$ in the distributional definition of $\varepsilon(u)$. |
| `compact : ∀ i j, HasCompactSupport (val i j)` (field of `SymUnitTensorField`) | `source` | Compact support of each component $\Phi_{ij}$. |
| `inside : ∀ i j, tsupport (val i j) ⊆ Ω` (field of `SymUnitTensorField`) | `source` | Topological support contained in $\Omega$ (properly encoding $C_c^\infty(\Omega)$ without the `volume.restrict` trap). |
| `symm : ∀ i j, val i j = val j i` (field of `SymUnitTensorField`) | `source` | Symmetry $\Phi_{ij} = \Phi_{ji}$, isolating the symmetric gradient $\varepsilon(u) = (Du + Du^T)/2$. |
| `bound : ∀ x, ∑ i, ∑ j, val i j x ^ 2 ≤ 1` (field of `SymUnitTensorField`) | `ruled` | Pointwise Frobenius unit-ball bound $\le 1$, giving the Frobenius total variation of $\varepsilon(u)$, equivalent to Temam–Strang (1.4)'s entrywise variation sum up to dimension-dependent constants (`plan.md` section 14; explicitly documented in Fidelity). |
| `u : E d → E d` (in `deformationVariation`, `MemBD`, `bdNorm`) | `source` | Ambient representative of the vector field $u : \Omega \to \mathbb{R}^d$ (values outside $\Omega$ are ignored). |

## Definition verdicts

1. **Body:** PASS. `SymUnitTensorField d Ω` encodes $C_c^\infty(\Omega; \mathrm{Sym}_d)$ with Frobenius norm $\le 1$; `deformationVariation Ω u` takes `⨆ Φ, ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)`; `MemBD Ω u` is `Integrable u (volume.restrict Ω) ∧ deformationVariation Ω u < ⊤`; `bdNorm Ω u` is `eLpNorm u 1 (volume.restrict Ω) + deformationVariation Ω u`.
2. **Carrier or type:** PASS. `SymUnitTensorField d Ω : Type`, `deformationVariation Ω u : ℝ≥0∞`, `MemBD Ω u : Prop`, `bdNorm Ω u : ℝ≥0∞`.
3. **Well-definedness independent of representatives:** PASS. All integrals and `eLpNorm` are over `volume.restrict Ω`, so changing `u` outside `Ω` or on a Lebesgue null subset of `Ω` leaves `deformationVariation Ω u`, `MemBD Ω u`, and `bdNorm Ω u` unchanged.
4. **Characterization vs. mere consistency:** PASS. For open $\Omega \subseteq \mathbb{R}^d$, `MemBD Ω u` characterizes Temam–Strang Definition 1.1 ($u \in L^1(\Omega; \mathbb{R}^d)$ and $\varepsilon(u)$ is a bounded symmetric matrix Radon measure on $\Omega$), and `bdNorm Ω u` is equivalent to Temam–Strang's norm (1.4) up to dimension-dependent constants.
5. **Arbitrary choice / junk values:** PASS. `SymUnitTensorField d Ω` is always nonempty (contains `0`) and closed under negation, so `ENNReal.ofReal` truncating negative pairings at `0` does not change the supremum. `coordDeriv (Φ.val i j) j` is genuine because `Φ.val i j` is `C^∞`, and for `u ∈ L^1(Ω)` every integrand is genuinely integrable because `∂_j Φ_{ij}` is bounded with compact support. No `Classical.choose` or division appears.

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Temam–Strang (1980) Definition 1.1 and (1.1)–(1.4), and explicitly explains the Frobenius vs. entrywise norm equivalence, the dropping of boundedness/$C^1$ boundary from the definition, and the `C^∞` test class.
- **Note against Lean:** All definitions in `AnalysisBase.Spec.BoundedVariation.Deformation` match the note's Statement, Behaviour, and Fidelity verbatim.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems on `Bounded-Deformation` itself (the branch currently has unrelated coherence warnings on other BD notes).
