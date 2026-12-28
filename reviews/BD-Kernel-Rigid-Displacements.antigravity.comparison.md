# Audit comparison: `BD-Kernel-Rigid-Displacements`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged. Since the earlier audit at `581ce3d6`, commit `70befa033` added the link to `[[Bounded-Variation]]` in the Statement section (resolving the coherence warning noted below) and recorded the owner's ruling R21 for `IsConnected Ω` in the Fidelity section; `AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero` in `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean` and the definitions in `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean` are unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Roger Temam and Gilbert Strang, *Functions of bounded deformation*, Arch. Rational Mech. Anal. 75 (1980), pp. 7–21 (`literature/papers/TemamStrang1980/TemamStrang1980.pdf`), Section 2.2, equations (2.10)–(2.11), p. 17.
- **Premises and statement in source:**
  - Let $\Omega \subseteq \mathbb{R}^N$ be an open set (Temam–Strang omit connectedness in (2.10)–(2.11), though the characterization fails on disconnected open sets such as two disjoint balls; owner's ruling R21 in `pending_decisions.md` and `docs/SPEC_CHANGES.md` confirms keeping `IsConnected Ω`).
  - Temam–Strang state (2.10) for distributions $u \in \mathcal{D}'(\Omega)^N$ with $\varepsilon_{ij}(u) = 0$ for all $i, j$ and apply it to $BD(\Omega) \subseteq L^1(\Omega)^N$; the note here explicitly states the $L^1(\Omega; \mathbb{R}^d)$ / $BD(\Omega)$ version ($u \in L^1(\Omega; \mathbb{R}^d)$ with $|\varepsilon(u)|(\Omega) = 0$).
- **Conclusion in source:** There exists a rigid displacement $r(x) = a + Bx$ ($a \in \mathbb{R}^d$, $B$ skew-adjoint) such that $u = r$ almost everywhere on $\Omega$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero` in `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean:34`, using `deformationVariation` / `SymUnitTensorField` and `IsRigidMotion` from `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $N$ of $\mathbb{R}^N$ in Temam–Strang (2.10)–(2.11); includes $d = 0$, where `E 0` is a singleton and `r = 0` satisfies the conclusion trivially. |
| `{Ω : Set (E d)}` | `source` | Open domain $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `source` | Openness of $\Omega$ in Temam–Strang Section 1.1 and (2.10). |
| `(hc : IsConnected Ω)` | `ruled (pending_decisions.md, R21)` | Connectedness of $\Omega$, recorded by the owner's ruling R21 in `pending_decisions.md` and `docs/SPEC_CHANGES.md` (10 December 2026); mathematically essential because distinct rigid displacements on two disjoint balls have zero deformation variation. |
| `{u : E d → E d}` | `source` | Vector field $u$ on $\Omega$. |
| `(hu : Integrable u (volume.restrict Ω))` | `source` | $u \in L^1(\Omega; \mathbb{R}^d)$ (the BD-space ambient integrability from Definition 1.1, explicitly stated in the note's Statement; also ensures the distributional symmetric gradient pairings in `deformationVariation` are genuine integrals). |
| `(h0 : deformationVariation Ω u = 0)` | `source` | Vanishing total deformation $|\varepsilon(u)|(\Omega) = 0$ (equivalent to $\varepsilon_{ij}(u) = 0$ in $\mathcal{D}'(\Omega)$ for all $i, j$ by testing `SymUnitTensorField` with $\pm\varphi e_i \otimes e_i$ and $\pm\varphi(e_i \otimes e_j + e_j \otimes e_i)$ for $|\varphi| \le 1/\sqrt{2}$). |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero` in `Challenges/AnalysisBase/BoundedVariation/DeformationStructure.lean:34` matches the Statement and Fidelity sections of `vault/AnalysisBase/BoundedVariation/BD-Kernel-Rigid-Displacements.md` verbatim. The note states the $L^1(\Omega; \mathbb{R}^d)$ form rather than claiming general distributions $\mathcal{D}'(\Omega)^d$, and `IsRigidMotion` (`∃ a B, (∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) ∧ ∀ x, r x = a + B x`) matches (2.11).
- **Witnesses:** The existential rigid displacement `r : E d → E d` with `IsRigidMotion r` depends on `u` and `Ω`, matching Temam–Strang (2.10)–(2.11).
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $u = 0$, $r = 0$. `hu : Integrable u (volume.restrict Ω)` and smooth compactly supported test tensors `Φ : SymUnitTensorField d Ω` guarantee that every Bochner integral in `deformationVariation Ω u` is of an integrable function, with no zero-fallback degeneracy.
- **Coherence warnings:** `mfg.py coherence` now reports `coherence: 1097 notes, 0 problems` (the previously flagged missing link to `Bounded-Variation` is resolved; there are no argumentless `Prop`s or mathematical fidelity warnings in the closure).

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes the identification of the kernel of $\varepsilon$ on connected open sets in $L^1(\Omega; \mathbb{R}^d)$ with rigid displacements, with `IsConnected Ω` covered by ruling R21 and no excess hypotheses.
