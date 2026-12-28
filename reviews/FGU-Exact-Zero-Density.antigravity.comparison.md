Verdict: PASS

# Audit comparison: `FGU-Exact-Zero-Density`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Zero-Density.md`
- **Lean declarations:** `StationaryMFGExact.extendedH`, `StationaryMFGExact.flux`, `StationaryMFGExact.FluxLimit`, `.mk`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:107-122` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, `(H2)` (`a:Hat0`, lines 383–396) and `(H3)` (`a:mDpHat0`, lines 398–415)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

- **`(H2)` (`a:Hat0`, lines 383–396):** For a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, $\lim_{m \to 0^+} H(x, p, m)$ exists in $\mathbb{R} \cup \{\infty\}$, defining $\widetilde H(x, p, m) = H(x, p, m)$ for $m > 0$ and $\lim_{m \to 0^+} H(x, p, m)$ for $m = 0$.
- **`(H3)` (`a:mDpHat0`, lines 398–415):** For a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, $\lim_{m \to 0^+} m D_p H(x, p, m)$ exists in $\mathbb{R}^d$, and the extended map $J(x, p, m)$ ($m D_p H(x, p, m)$ for $m > 0$, the limit for $m = 0$) is continuous on $\mathbb{R}^d \times [0, \infty)$ for a.e. $x \in \mathbb{T}^d$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all declarations) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(H : Point d → Point d → ℝ → ℝ)` (`extendedH`) | source | Hamiltonian `H` |
| `(DpH : Point d → Point d → ℝ → Point d)` (`flux`, `FluxLimit`) | source | Momentum gradient `D_p H` |
| `(x p : Point d)`, `(m : ℝ)` (`extendedH`, `flux`) | source | Evaluation point `(x, p, m)` |
| `FluxLimit.exists_limit` | source | Existence of `lim_{m→0⁺} m • DpH x p m` in `ℝ^d` for a.e. `x` and all `p` (`a:mDpHat0`) |
| `FluxLimit.continuous_flux` | source | Continuity of `flux DpH x` on `{(p, m) : 0 ≤ m}` for a.e. `x` (`a:mDpHat0`) |

## Separate verdicts for the definitions

1. **Body:** `extendedH` returns `(H x p m : WithTop ℝ)` for `0 < m` and uses `Classical.epsilon` for the `𝓝[>] 0` limit in `WithTop ℝ` otherwise; `flux` returns `m • DpH x p m` for `0 < m` and `limUnder (𝓝[>] 0) fun s => s • DpH x p s` otherwise; `FluxLimit` states existence of the limit and continuity on `ℝ^d × [0, ∞)` for a.e. `x`.
2. **Carrier / type:** `extendedH` maps into `WithTop ℝ` (exact match to $\mathbb{R} \cup \{\infty\}$); `flux` maps into `Point d`; `FluxLimit` is a `Prop`-valued structure.
3. **Well-definedness independent of representatives:** `FluxLimit` uses `∀ᵐ x ∂cubeMeasure d`, and both `extendedH` and `flux` depend only on the values of `H`/`DpH` at `s > 0` for each fixed `(x, p)`.
4. **Characterization vs consistency:** Unlike `FGU-Limiting-Flux` (which takes `J` as an external datum), `flux` is canonically determined by `DpH`, matching `(H3)` verbatim; `extendedH` matches `(H2)` verbatim whenever the limit exists.
5. **Arbitrary choices / junk values:** Both `WithTop ℝ` and `Point d` are Hausdorff spaces (and `𝓝[>] (0 : ℝ)` is `NeBot`), so whenever the right-hand limit exists, `Classical.epsilon` in `extendedH` and `limUnder` in `flux` return that unique limit. Outside existence of the limit, the value is unspecified, and `m < 0` is off-domain and unused (`m ≥ 0` a.e. in all solutions). All of this is accurately stated in the note's `## Statement` and `## Fidelity`.

## Checks

- **Vacuity:** Non-vacuous (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `DpH(x,p,m) = 2 p`, where `flux` vanishes at `m = 0` and `extendedH` equals `euclNorm p ^ 2`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Zero-Density`.
