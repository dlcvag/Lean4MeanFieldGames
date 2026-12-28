# Fidelity audit: `Action-Minimizer`

Re-audited on 12 December 2026 against fingerprint `e08b8e183b4ddf8fd82e7da3cf944b59ede0982fce271bc3782ff46dc78fe0dd` after commits `e557eff1c` and `979493824` (`docs/SPEC_CHANGES.md`, 12 December 2026) resolved all three defects from the earlier objection at `670ca726` (torus-endpoint comparison modulo $\mathbb{Z}^n$, `IntervalIntegrable` requirement on both `ω` and `ω'`, `0 < T` guard, and updated note prose/docstring).

- **Note:** `vault/PDEBase/Control/Action-Minimizer.md`
- **Lean declaration:** `PDEBase.Control.IsActionMinimizer` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:94-103`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `e08b8e183b4ddf8fd82e7da3cf944b59ede0982fce271bc3782ff46dc78fe0dd` (earlier objection at `670ca726`: `48ef2ba01942ce63479b93753583c2bd07f7d23cbb6f0c14de6e2f875dc1c341`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Chapter 7 (`literature/books/Tran2021/chapter-weakkam.tex`), standing assumptions `\eqref{eq: H weak KAM}` and `\eqref{eq: L weak KAM}` (lines 17–30) and Definition 7.1 (lines 97–109); also used in Appendix D Theorem D.6 (`literature/books/Tran2021/appendix-minimizers.tex`, lines 210–214).

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex` (lines 17–30 and 97–109):
- Standing assumption `\eqref{eq: L weak KAM}`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for some $\theta > 0$ and all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$.
- Action functional (lines 97–100): given $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ for some $T > 0$,
  $$A_T[\gamma] = \int_0^T L(\gamma(s), \gamma'(s))\,ds.$$
- **Definition 7.1** (lines 102–109): let $\xi \in \mathrm{AC}([0, T], \mathbb{T}^n)$ for some given $T > 0$. We say that $\xi$ is a *minimizer* of $A_T[\cdot]$ if $A_T[\xi] \le A_T[\gamma]$ for all $\gamma \in \mathrm{AC}([0, T], \mathbb{T}^n)$ with $\gamma(0) = \xi(0)$ and $\gamma(T) = \xi(T)$ in $\mathbb{T}^n$.

## Binder and hypothesis table

Every binder of `PDEBase.Control.IsActionMinimizer` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:94-103`; the predicate uses no bundled structure in its parameters):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{T}^n, \mathbb{R}^n$ (includes $n = 0$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | standing | Lagrangian $L(y, v)$ lifted from $\mathbb{T}^n \times \mathbb{R}^n$ to $\mathbb{R}^n \times \mathbb{R}^n$ (`\eqref{eq: L weak KAM}`); periodicity and Tonelli regularity are imposed by the theorems that use `IsActionMinimizer`. |
| `(T : ℝ)` | source | Time horizon $T$ of Definition 7.1 (`chapter-weakkam.tex:103`); positivity `0 < T` is enforced directly inside the body of `IsActionMinimizer`. |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | source | Initial point $\xi(0)$ lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$, encoding the curve $\gamma_\omega(s) = x_0 + \int_0^s \omega(\sigma)\,d\sigma$. |
| `(ω : ℝ → EuclideanSpace ℝ (Fin n))` | source | Velocity $\xi'$ of the curve $\xi$ via `path x₀ 0 ω`; admissibility (`Admissible 2 T 0 ω` and `IntervalIntegrable`) is checked inside the body. |

No `excess` hypotheses appear.

## Five separate definition verdicts

1. **Body — PASS:**
   - `IsActionMinimizer L T x₀ ω` is defined as:
     - `0 < T` (eliminating `T ≤ 0` degeneracy and `T < 0` sign reversal);
     - `Admissible 2 T 0 ω` ($\omega \in L^2((0, T])$) and `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T`;
     - for every `ω'` with `Admissible 2 T 0 ω'`, `IntervalIntegrable (fun s => L (path x₀ 0 ω' s) (ω' s)) volume 0 T`, and `∃ k : Fin n → ℤ, path x₀ 0 ω' T = path x₀ 0 ω T + WithLp.toLp 2 (fun i => (k i : ℝ))` (same endpoint on $\mathbb{T}^n$), `lagAction L T x₀ ω ≤ lagAction L T x₀ ω'`.
   - Every action compared is the genuine finite Lebesgue integral of an interval-integrable function over $[0, T]$ with $T > 0$.
2. **Carrier / type — PASS:**
   - Predicate `Prop` on `(L, T, x₀, ω)` in the explicit Euclidean periodic-lift setting (`EuclideanSpace ℝ (Fin n)`), matching `plan.md` section 14 and the package's `Control` specification layer.
3. **Well-definedness independently of representatives — PASS:**
   - Since `0 < T` is enforced inside the predicate, `Admissible 2 T 0 ω`, `path x₀ 0 ω s` for $s \in [0, T]$, `IntervalIntegrable ... volume 0 T`, and `lagAction L T x₀ ω` depend solely on the Lebesgue-a.e. equivalence class of `ω` on `(0, T]`.
   - Whenever $L(\cdot, v)$ is $\mathbb{Z}^n$-periodic, shifting the lift $x_0 \mapsto x_0 + m$ ($m \in \mathbb{Z}^n$) shifts `path` by $m$ and leaves `lagAction`, integrability, the torus-endpoint relation, and `IsActionMinimizer L T x₀ ω` invariant.
4. **Characterization of what the source means (Tran Definition 7.1) — PASS:**
   - Under `IsPeriodicTonelli L θ`, every curve $\xi \in \mathrm{AC}([0, T], \mathbb{T}^n)$ starting at $x_0 \bmod \mathbb{Z}^n$ lifts uniquely to a path in $\mathbb{R}^n$ starting at $x_0$ with the same action, and two such lifts end at the same point of $\mathbb{T}^n$ iff their $\mathbb{R}^n$ endpoints differ by $k \in \mathbb{Z}^n$.
   - By the quadratic lower and upper bounds of `IsPeriodicTonelli L θ` (`hL.quadratic_bounds`), an $\mathrm{AC}([0, T])$ curve has finite action iff its velocity lies in $L^2((0, T])$ and its action integrand is integrable (and every $L^2$ velocity has integrable action by `intervalIntegrable_lag_path`). Because straight-line competitors always have finite action, curves of infinite action neither minimize nor beat finite-action curves. Thus under `IsPeriodicTonelli L θ`, `IsActionMinimizer` characterizes Tran's Definition 7.1 verbatim.
   - The earlier counterexample ($n = 1, T = 1, L = \frac{1}{2}v^2, x_0 = 0, \omega \equiv 1$) is now properly rejected by the competitor $\omega' \equiv 0$ (whose endpoint $0$ differs from $1$ by $k = -1 \in \mathbb{Z}$ and whose action is $0 < \frac{1}{2}$).
5. **Arbitrary choice / junk values — PASS:**
   - No `Classical.choose` and no Bochner junk values: `0 < T` and `IntervalIntegrable` on both `ω` and every competitor `ω'` ensure every `lagAction` evaluated is a genuine finite integral (the earlier $L = v^4 + 1$ counterexample with $\omega'(s) = s^{-1/3}$ is excluded as non-integrable, and for $T \le 0$ the predicate is cleanly `False`).

## Comparison checks

- **Source against note:** Faithful. `vault/PDEBase/Control/Action-Minimizer.md` matches Definition 7.1 (`chapter-weakkam.tex`, lines 102–109), accurately documents the $\mathbb{R}^n$-lift representation and $L^2$/integrability equivalence under `IsPeriodicTonelli`, logs the 12 December 2026 spec change (`docs/SPEC_CHANGES.md`), and gives accurate behaviour examples and cross-references (`Action-Minimizer-Speed-Bound`).
- **Note against Lean:** Exact match between `vault/PDEBase/Control/Action-Minimizer.md` and `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:79-103`, including the Lean docstring.
- **Vacuity and non-triviality:** Satisfiable ($L(y, v) = \frac{1}{2}\lVert v \rVert^2$, $T > 0$, $\omega \equiv 0$; also valid at $n = 0$ for $T > 0$) and non-trivial ($L(y, v) = \frac{1}{2}v^2$, $n = T = 1$, $\omega \equiv 1$ fails `IsActionMinimizer`; any $T \le 0$ fails `IsActionMinimizer`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` on this branch reports 1 unrelated problem (`docs/ledger.csv` out of date, refreshed on audit commit) and zero warnings or zero-argument `Prop` definitions for `Action-Minimizer`.
