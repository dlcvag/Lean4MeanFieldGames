# Fidelity audit: `GR-Weak-Solution`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Weak-Solution.md`
- **Lean:** `GomesRicciardiChallenge.IsWeakSolution`, `GomesRicciardiChallenge.IsWeakSolution.mk`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Problem `problem_mfg`, l. 388; Problem `var2`, l. 489–492; Definition `defmfg`, l. 779–826).
- **Fingerprint:** `fdc2068c67ce930644f55decbfe9f053d370c73add98aa8f3223851f9baaa499`

## Premises first

From `final_version.tex`, Definition `defmfg` (lines 779–818) in the setting of Problem `problem_mfg` and Assumptions `hp`, `hp3`:
- A pair $(u, m) \in BV(Q_T) \times L^q(Q_T)$ with $m \ge 0$ a.e. (line 388) is a weak solution if:
  1. $u$ is a distributional subsolution of $-u_t + H(x, \nabla u) \le f(t, x, m)$: for every $\phi \in \mathcal{C}_c^{1,0}((0,T] \times \overline{\Omega})$ with $\phi \ge 0$,
     $$\iint_{Q_T} (u \phi_t + H(x, \nabla u)\phi)\,dx\,dt \le \iint_{Q_T} f(t,x,m)\phi\,dx\,dt + \int_\Omega u_T(x)\phi(T,x)\,dx,$$
     and $u(T, x) = u_T(x)$ in the trace sense.
  2. Almost everywhere on $\{m > 0\}$, $-u_t^{ac} + H(x, \nabla u) = f(t, x, m)$.
  3. $m$ satisfies the Fokker–Planck equation in the sense of (1.7) (`either`) with $w = -m H_p(x, \nabla u)$: for all $\xi \in W^{1,\infty}(Q_T)$ with $\xi(T, \cdot) = 0$,
     $$\iint_{Q_T} (m \xi_t + w \cdot \nabla\xi)\,dx\,dt + \int_\Omega \xi(0, x) m_0(x)\,dx + \int_0^T\!\!\int_{\partial\Omega} j\xi\,dx\,dt = 0.$$
  4. $(1 + m)|\nabla u|^r \in L^1(Q_T)$.
  5. Energy equality `dual_eq` with $w = -m H_p(x, \nabla u)$ and $\alpha = f(t, x, m)$:
     $$\int_\Omega u(0) m_0\,dx + \int_0^T\!\!\int_{\partial\Omega} j u\,dx\,dt = \int_\Omega m(T, x) u_T(x)\,dx + \iint_{Q_T} \left[m L\left(x, \frac{w}{m}\right) + m \alpha\right] dx\,dt,$$
     where $m L(x, w/m) = m H^*(x, H_p(x, \nabla u))$ for $m > 0$ and $0$ for $m = 0$ (lines 822–824).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}`, `(a b : Point N)`, `(T : ℝ)` | source | Box and terminal time |
| `(H : Point N → Point N → ℝ)`, `(Hp : Point N → Point N → Point N)`, `(f : ℝ → Point N → ℝ → ℝ)`, `(m0 : Point N → ℝ)`, `(j : SpaceTime N → ℝ)`, `(uT : Point N → ℝ)`, `(q r : ℝ)` | source | Problem data and exponents (`problem_mfg`, `hp`, `defmfg`) |
| `(u m : SpaceTime N → ℝ)` | source | Solution pair $(u, m)$ (`defmfg`, l. 780) |
| `(g : SpaceTime N → Point N)`, `(τ : SignedMeasure (SpaceTime N))`, `(u0 uEnd : Point N → ℝ)`, `(uLat : SpaceTime N → ℝ)` | ruled | Anisotropic BV gradient, time-measure, and trace witnesses; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `IsWeakSolution.value_bv` | ruled | `IsAnisoBV a b T u g τ u0 uEnd uLat` (all 8 fields classified in `GR-Anisotropic-BV`); owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `IsWeakSolution.density_lq` | source | $m \in L^q(Q_T)$ (`defmfg`, l. 780) |
| `IsWeakSolution.density_nonneg` | source | $m \ge 0$ a.e. (`problem_mfg`, l. 388; owner decision of 24 November 2026, `docs/GR_GU_QUESTIONS.md`, question 5) |
| `IsWeakSolution.weighted_gradient` | source | $(1 + m)|\nabla u|^r \in L^1(Q_T)$ (`defmfg` item 4, l. 810) |
| `IsWeakSolution.hj_sub` | source | Distributional HJB subsolution inequality (`defmfg` item 1, l. 789–793), with explicit integrability of $H(x,g)\varphi$ and $f(t,x,m)\varphi$ (l. 819–826) |
| `IsWeakSolution.terminal_trace` | source | $u(T, x) = u_T(x)$ a.e. in trace sense (`defmfg` item 1, l. 795; restored in `docs/SPEC_CHANGES.md`, 17 November 2026) |
| `IsWeakSolution.hj_eq` | source | $-u_t^{ac} + H(x, \nabla u) = f(t, x, m)$ a.e. on $\{m > 0\}$ (`defmfg` item 2, l. 796–800) |
| `IsWeakSolution.transport` | ruled | Weak transport equation with $w = -m H_p(x, g)$ against `TestLip` (`defmfg` item 3, l. 801–809; $W^{1,\infty}$ test class confirmed by owner decision of 24 November 2026, `docs/GR_GU_QUESTIONS.md`, question 6), with explicit integrability of $m \xi_t$ and $w \cdot \nabla\xi$ |
| `IsWeakSolution.energy_integrable` | source | Integrability of $m(H^*(x, H_p(x, g)) + f(t, x, m))$ (`defmfg`, l. 821–826) |
| `IsWeakSolution.energy_eq` | ruled | Energy equality `dual_eq` (`defmfg` item 5, l. 811–816) with `terminalPairing` replacing normal-trace $m(T)$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 4) |

## Definition checks

- **Body:** Every item 1–5 of Definition `defmfg` is faithfully encoded with exact signs, quantifiers, and exponents. Writing $m H^*(x, H_p(x, g))$ avoids division by $m = 0$ and agrees with $m L(x, w/m)$ at both $m > 0$ (lines 822–824) and $m = 0$ (both equal $0$).
- **Carrier / type:** `Prop`-valued structure taking data, exponents, $(u, m)$, and the BV witnesses.
- **Representative independence:** Modifying $u, m, g, u_0, u_{\rm End}, u_{\rm Lat}$ on null sets of their respective measures preserves every field (`IsAnisoBV`, `MemLp`, `∀ᵐ`, `Integrable`, and all Bochner integrals).
- **Characterization:** Within the paper's scope (data satisfying `Hypothesis` and `HypothesisPositive`), `IsWeakSolution` faithfully characterizes Definition `defmfg`: every unannotated integral ($u \varphi_t$, $u_T \varphi(T)$, $\xi(0) m_0$, $j \xi$, $u_0 m_0$, $j u_{\rm Lat}$, $w \cdot \nabla u_T$, $u_T m_0$, $j u_T$) is automatically integrable by `IsAnisoBV`, `Hypothesis`, `HypothesisPositive`, and `weighted_gradient`, and `Hstar` is finite on $\Omega \times \mathbb{R}^N$. Outside that scope, the predicate does not guard against unbounded `Hstar` or non-integrable data; the note's Statement explicitly declares this scope and even displays the counterexample ($H(x,p) = -p^2$) for data outside `Hypothesis`.
- **Arbitrary choice / junk values:** No `Classical.choose`. Within `Hypothesis` + `HypothesisPositive`, no integral or `Hstar` hits a junk value. Outside that scope, the Statement explicitly warns of the `Hstar` real-supremum convention and unannotated integrals.

## Source vs note and note vs Lean

- Source vs note: Accurate; both Statement and Fidelity clearly state the scope (`Hypothesis` + `HypothesisPositive`), the out-of-scope counterexample, and all 24 November 2026 owner decisions (`docs/GR_GU_QUESTIONS.md`, questions 2–6).
- Note vs Lean: Every clause in the Statement matches the corresponding field of `IsWeakSolution` verbatim.
- Non-vacuity: Guaranteed by `thm_mainalt_existence` applied to `Papers.GomesRicciardi2026.NonVacuity`.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Weak-Solution`.

Verdict: PASS
