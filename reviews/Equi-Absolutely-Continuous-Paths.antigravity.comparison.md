# Fidelity audit: `Equi-Absolutely-Continuous-Paths`

Re-audited on 12 December 2026 against fingerprint `a00febb429700687c68566bf9be892b66ff88f53d4967663427b2f1bbf4b3688` after commits `979493824` and `2600c9435` resolved both defects from the earlier objection at `6bea3c87` (fixing the false $1/2$-Hölder claim in `## Behaviour`, adding the required `[[Velocity-Path]]` link in `## Statement`, and stating the unordered interval `[\min(a, b), \max(a, b)]` matching `uIcc a b`).

- **Note:** `vault/PDEBase/Control/Equi-Absolutely-Continuous-Paths.md`
- **Lean declaration:** `PDEBase.Control.EquiAbsolutelyContinuousOnInterval` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:60-63`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `a00febb429700687c68566bf9be892b66ff88f53d4967663427b2f1bbf4b3688` (earlier objection at `6bea3c87`: `8ee632085ef5d17a2112c839c5482d68f8a0d6986c8d4ce522ceb7b879489dd7`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix D (`literature/books/Tran2021/appendix-minimizers.tex`), Lemma D.5 (`lem: gam k compact`, lines 161–178).

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In `literature/books/Tran2021/appendix-minimizers.tex` (lines 79–93, 161–178):
- Setting of Lemma D.3 / Lemma D.5: a sequence $\{\gamma_k\}_{k \in \mathbb{N}} \subset \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma_k(T) = x_1$ and uniformly bounded action $\int_0^T L(\gamma_k, \gamma_k')\,ds \le C$.
- Lemma D.5 states that $\{\gamma_k\}$ is *equi-absolutely continuous* on $[0, T]$, using the standard mathematical definition without printing it explicitly: for every $\varepsilon > 0$ there exists $\delta > 0$ such that for every $k \in \mathbb{N}$ and every finite family of pairwise disjoint subintervals $(a_i, b_i) \subseteq [0, T]$ with $\sum_i (b_i - a_i) < \delta$, $\sum_i \mathrm{dist}(\gamma_k(a_i), \gamma_k(b_i)) < \varepsilon$. (In the proof, lines 172–175, Tran proves $\int_B \lvert \gamma_k'(s) \rvert\,ds \le C \lvert B \rvert^{1/2}$ for every Borel set $B \subset [0, T]$, yielding $\sum_i \lvert \gamma_k(b_i) - \gamma_k(a_i) \rvert \le C \left(\sum_i (b_i - a_i)\right)^{1/2}$.)

## Binder and hypothesis table

Every binder of `PDEBase.Control.EquiAbsolutelyContinuousOnInterval` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:60-63`; the definition uses no bundled structure):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$, lifted via `Euc n = EuclideanSpace ℝ (Fin n)` (includes $n = 0$). |
| `(γ : ℕ → ℝ → PDEBase.Control.Euc n)` | source | Sequence $\{\gamma_k\}_{k \in \mathbb{N}}$ of paths lifted to $\mathbb{R}^n$. |
| `(a : ℝ)` | source | First interval endpoint (specialized to $0$ in Lemma D.5; Lean uses the unordered interval `uIcc a b` matching Mathlib's `AbsolutelyContinuousOnInterval`). |
| `(b : ℝ)` | source | Second interval endpoint (specialized to $T$ in Lemma D.5; symmetric with `a` via `uIcc a b`). |

No `excess` hypotheses appear.

## Five separate definition verdicts

1. **Body — PASS:**
   - `∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ E ∈ AbsolutelyContinuousOnInterval.disjWithin a b, ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ → ∑ i ∈ Finset.range E.1, dist (γ k (E.2 i).1) (γ k (E.2 i).2) < ε`.
   - Exact uniform-in-$k$ form of Mathlib's `absolutelyContinuousOnInterval_iff`, where `disjWithin a b` consists of finite families of endpoint pairs in `uIcc a b = [min a b, max a b]` whose unordered half-open intervals `uIoc (E.2 i).1 (E.2 i).2` are pairwise disjoint.
2. **Carrier / type — PASS:**
   - Sequences `γ : ℕ → ℝ → Euc n` on unordered intervals `uIcc a b`, matching the explicit Euclidean periodic-lift setting of `plan.md` section 14 and Mathlib's `AbsolutelyContinuousOnInterval`.
3. **Well-defined independently of representatives — PASS:**
   - Depends solely on the values of `γ k` on `uIcc a b` for each `k : ℕ`, and is symmetric in `a` and `b`.
4. **Characterization of what the source means — PASS:**
   - Exact standard $\varepsilon$–$\delta$ characterization of equi-absolute continuity of a sequence of curves on the closed interval between $a$ and $b$ (`[a, b]` when $a \le b$), matching Tran Lemma D.5 (`(a, b) = (0, T)`).
5. **Arbitrary choice / junk values — PASS:**
   - Uses only `dist` and `Finset.sum` on `ℝ` and `Euc n`; no `Classical.choose`, derivatives, integrals, or divisions occur, and no junk values arise.

## Comparison checks

- **Source against note:** Faithful. `vault/PDEBase/Control/Equi-Absolutely-Continuous-Paths.md` accurately states the unordered-interval $\varepsilon$–$\delta$ definition (`[\min(a, b), \max(a, b)]`), accurately characterizes equi-absolute continuity for Lipschitz and uniformly $L^2$-bounded velocity families (and explicitly rules out $1/2$-Hölder via $f(t) = t\sin(\pi/t)$, $f(0) = 0$), and links `[[Velocity-Path]]`.
- **Note against Lean:** Exact match between `vault/PDEBase/Control/Equi-Absolutely-Continuous-Paths.md` and `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:58-63`.
- **Vacuity and non-triviality:** Satisfiable (constant sequence of Lipschitz paths; also holds at $n = 0$ and $a = b$) and non-trivial ($\gamma_k(t) = \sin(kt)$ on $[0, 1]$ fails equi-absolute continuity).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `1336 notes, 0 problems` with zero mechanical warnings (the earlier missing `[[Velocity-Path]]` link is fixed, and no zero-argument `Prop` appears in its closure).
