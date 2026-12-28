Verdict: PASS

# Audit Comparison: FGU-Extended-Hamiltonian

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Extended-Hamiltonian.md`
- **Lean declaration:** `StationaryMFGChallenge.Hamiltonian.Hext` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `bdb857d1f4b913e629c24e7d4b2f354a14531474cdd03b15baa3ad08c0bcd19d`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), `(H2)` (`a:Hat0`) and Remark `rmk:cxty` (lines 436–437).

## Source Reconstruction

In `FGU-monotone_revised.tex`, `(H2)` (`a:Hat0`) and Remark `rmk:cxty` (lines 436–437) extend $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ to $m = 0$ with values in $\mathbb{R} \cup \{+\infty\}$ by setting
$$
H(x, p, 0) = \lim_{m \to 0^+} H(x, p, m) \in \mathbb{R} \cup \{+\infty\}
$$
(which exists for a.e. $x$ and all $p$ under Assumption `onH.monotone` because $m \mapsto H(x, p, m)$ is nonincreasing).

## Definition Verdicts

1. **Body:** `if 0 < m then ((H x p m : ℝ) : WithTop ℝ) else Classical.epsilon (fun L : WithTop ℝ => Tendsto (fun m => ((H x p m : ℝ) : WithTop ℝ)) (𝓝[>] 0) (𝓝 L))` — exact right limit at `0` in `WithTop ℝ` for `m ≤ 0` and `H x p m` for `m > 0`. **PASS.**
2. **Carrier / type:** `{d : ℕ} (H : Point d → Point d → ℝ → ℝ) : Point d → Point d → ℝ → WithTop ℝ` — `WithTop ℝ` ($\mathbb{R} \cup \{+\infty\}$) matches the paper's codomain (allowing $+\infty$ at $m = 0$ without needing $-\infty$). **PASS.**
3. **Well-definedness independent of representatives:** Because `WithTop ℝ` is Hausdorff (order topology), the limit `L` along `𝓝[>] 0` is unique whenever it exists, so `Classical.epsilon` returns that unique limit regardless of choice. **PASS.**
4. **Characterization vs. mere consistency:** Exactly defines the right-limit extension of $H$ to $m = 0$ in $\mathbb{R} \cup \{+\infty\}$ (matching the Palomar challenge adopted verbatim in `docs/SPEC_CHANGES.md`). **PASS.**
5. **Arbitrary choice / junk values:** Uses `Classical.epsilon`, which returns an arbitrary element of `WithTop ℝ` when the right limit does not exist (and uses the same value for `m < 0`). Both behaviors are transparently documented in Statement, Fidelity, and `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-EXTENSION-AT-ZERO`), and under `HypothesisMonotone` the limit exists for a.e. $x$ and all $p$, while solutions satisfy `m ≥ 0` a.e. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Extended-Hamiltonian`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in FGU2025 `(H2)` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(x p : Point d)` (arguments of returned function) | source | Spatial point $x$ and momentum $p$ in FGU2025 `(H2)`. |
| `(m : ℝ)` (argument of returned function) | source | Density argument $m$ ($m > 0$ gives $H(x, p, m)$, $m = 0$ gives the right limit; $m < 0$ unused). |
