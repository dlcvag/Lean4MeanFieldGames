# Fidelity audit: Bounded-Hamiltonian

Rechecked on 12 December 2026; the statement is unchanged. (Updated fingerprint `6f748ab9a5856d49cd6bcec662a658661ab159770cfea8dbe7cbcae77cadc890`; `git diff 93c4893a HEAD` confirms that only the auto-generated constructor `"PDEBase.Parabolic.IsBoundedHamiltonian.mk"` was added to the `lean:` list of `vault/PDEBase/Parabolic/Bounded-Hamiltonian.md`, leaving the mathematical statement and Lean definitions unchanged.)

- **Note:** `Bounded-Hamiltonian` (`vault/PDEBase/Parabolic/Bounded-Hamiltonian.md`)
- **Lean declarations:** `PDEBase.Parabolic.Eucl`, `PDEBase.Parabolic.hamF`, `PDEBase.Parabolic.IsBoundedHamiltonian` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38-50`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `\eqref{Lec7-coercivity of H}` (`chapter1-HJ.tex`, lines 1287–1293), `\eqref{con:H-static}` (lines 1423–1429), and lines 2076–2083; together with the owner's decision of 30 November 2026 (`docs/TRAN2021_PLAN.md`, section 14, alternative 3) and `docs/SPEC_CHANGES.md` (11 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `35d4afbd4ecb126a64abffd5f08ca53939464a99bfb6b62e92a9abdc8424ede1`

## Reconstructed premises from source

In Chapter 1 of Tran (2021) (`\eqref{Lec7-coercivity of H}`, lines 1287–1290, and `\eqref{con:H-static}`, lines 1423–1426), the regularity and boundedness hypothesis on the Hamiltonian `H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}` for the Bernstein gradient bound and static vanishing viscosity results is:
1. `H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)`, and
2. `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` for every `R > 0`.

On 30 November 2026 (`docs/TRAN2021_PLAN.md`, section 14, alternative 3), the owner ruled that because the library does not yet have Schauder/Hölder theory for heat potentials, the viscous Chapter 1 results are proved now under the stronger hypothesis `H \in C^3` with all derivatives up to order 3 bounded on `\mathbb{R}^n \times B(0, R)` for every `R`, placed in a single reusable definition so it can be weakened later when Hölder regularity is built. On 11 December 2026 (`docs/SPEC_CHANGES.md`), `Eucl`, `hamF`, and `IsBoundedHamiltonian` were moved unchanged into `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`.

## Binder and hypothesis audit

Covers all parameters and fields of `Eucl`, `hamF`, and `IsBoundedHamiltonian`.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` (`Eucl`, `hamF`, `IsBoundedHamiltonian`) | typing | Ambient spatial dimension of `\mathbb{R}^n = \mathrm{EuclideanSpace}\; \mathbb{R}\; (\mathrm{Fin}\; n)`. |
| `k : ℕ` (`IsBoundedHamiltonian`) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Regularity/boundedness order parameter (`k = 3` in `v0.1` per alternative 3; parameterized so the single definition covers general `k \in \mathbb{N}`). |
| `H : Eucl n → Eucl n → ℝ` (`hamF`, `IsBoundedHamiltonian`) | source | Autonomous Hamiltonian `H(x, p)` on `\mathbb{R}^n \times \mathbb{R}^n`. |
| `contDiff : ContDiff ℝ k (hamF H)` (`IsBoundedHamiltonian` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Global `C^k` smoothness of `\hat H(x, p) = H(x, p)` on `\mathbb{R}^n \times \mathbb{R}^n` (at `k = 3`, strengthens the book's `C^2` per alternative 3). |
| `bounded : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : Eucl n, ‖p‖ ≤ R → ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C` (`IsBoundedHamiltonian` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) | Uniform bound on all derivatives up to order `k` on `\mathbb{R}^n \times \overline{B}(0, R)` for every `R` (strengthens the book's `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` per alternative 3; closed vs open ball is equivalent since `R` is arbitrary). |

## Definition audit (five required verdicts)

1. **Body:**
   - `Eucl n` is the reducible abbreviation `EuclideanSpace ℝ (Fin n)`, matching `\mathbb{R}^n` with its standard Euclidean inner product and `\ell^2` norm.
   - `hamF H := fun z => H z.1 z.2` uncurries `H : Eucl n → Eucl n → ℝ` onto `Eucl n × Eucl n`.
   - `IsBoundedHamiltonian k H` bundles `contDiff : ContDiff ℝ k (hamF H)` and `bounded : ∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C`. Edge cases behave cleanly: for `R < 0` the hypothesis `‖p‖ ≤ R` is empty (`C = 0` witnesses it), for `R \ge 0` evaluating at `x = p = 0, j = 0` forces `0 \le C`, for `k = 0` it reduces to continuity plus boundedness on `\mathbb{R}^n \times \overline{B}(0, R)`, and for `n = 0` it holds for every constant function on the one-point space.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `Eucl : ℕ → Type`, `hamF : {n : ℕ} → (Eucl n → Eucl n → ℝ) → Eucl n × Eucl n → ℝ`, and `IsBoundedHamiltonian : {n : ℕ} → ℕ → (Eucl n → Eucl n → ℝ) → Prop`.
   - Appropriate types matching `PDEBase.Spec.Parabolic` conventions; `IsBoundedHamiltonian` is a `Prop` predicate rather than carrying extra data.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient or representative choice is involved; `hamF` and `IsBoundedHamiltonian` depend only on the extensional function values of `H`. Although `Eucl n × Eucl n` carries Mathlib's product sup norm rather than the Euclidean norm on `\mathbb{R}^{2n}`, the two norms are equivalent, so `ContDiff ℝ k` and the existence of a uniform bound `C` on `\mathbb{R}^n \times \overline{B}(0, R)` are invariant under norm choice.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Relative to Tran's `\eqref{Lec7-coercivity of H}` (`H \in C^2`, `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))`), `IsBoundedHamiltonian 3 H` is strictly stronger (requiring `C^3` and bounding all derivatives up to order 3, including `D_x H` and second/third derivatives, which implies `H, D_p H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))` on convex balls). This strengthening is explicitly ruled by the owner on 30 November 2026 (`docs/TRAN2021_PLAN.md`, section 14, alternative 3) and transparently recorded in `## Fidelity` and `docs/SPEC_CHANGES.md`. As the definition of the ruled hypothesis class, `IsBoundedHamiltonian k H` characterizes it accurately and matches the prose `## Statement` verbatim.
   - **Verdict on characterization:** Sound (under the recorded 30 November 2026 ruling).

5. **Arbitrary choices and junk values:**
   - No `Classical.choose`, integral, division, or `sSup`/`sInf` appears. Every `iteratedFDeriv ℝ j (hamF H) (x, p)` in `bounded` is taken for `j ≤ k` of a function assumed `ContDiff ℝ k` by `contDiff`, so every derivative is genuine and no junk values arise.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

Adding `PDEBase.Parabolic.IsBoundedHamiltonian.mk` to `lean:` cleared the earlier `.mk` constructor notice; `mfg.py coherence` now reports no warnings or errors for `Bounded-Hamiltonian`, and there is no zero-argument `Prop` in its closure.

Verdict: PASS
