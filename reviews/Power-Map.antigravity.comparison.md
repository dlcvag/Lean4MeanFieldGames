# Fidelity audit: `Power-Map`

- **Note:** `vault/AnalysisBase/Monotone/Power-Map.md`
- **Lean declaration:** `AnalysisBase.Monotone.powerMap` (`lean/AnalysisBase/Spec/Monotone/PowerMap.lean:28–29`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Fingerprint:** `8b4829c7dac5ba65a4957014198831f635101d8b8b447d7b09f5a411a1492061`
- **Source:** Standard pointwise $p$-power duality map of $L^p$ and the $p$-Laplacian (no single textbook source listed in frontmatter; moved unchanged into `Spec/` on 12 December 2026 per `docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In standard monotone-operator and $p$-Laplacian theory (general real normed space per `plan.md` section 14):
- Let $E$ be a real normed space and $p \in \mathbb{R}$ (with $p > 1$ and an inner product when forming monotonicity and continuity results).
- The $p$-power map sends $v \in E$ to $\lVert v \rVert^{p - 2} v$ for $v \neq 0$, and $0$ for $v = 0$.
- For $p > 1$ on an inner product space, $\lVert \lVert v \rVert^{p - 2} v \rVert = \lVert v \rVert^{p - 1}$, $\langle \lVert v \rVert^{p - 2} v, v \rangle = \lVert v \rVert^p$, the map is continuous at $0$ (including $1 < p < 2$) and strictly monotone, and for $E = \mathbb{R}$ it is $t \mapsto \lvert t \rvert^{p - 2} t$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Monotone.powerMap` (`lean/AnalysisBase/Spec/Monotone/PowerMap.lean:28–29`) is listed below (the definition takes no project-defined bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `E` | `{E : Type*}` | source | Ambient real normed space $E$ (general normed space per `plan.md` section 14). |
| `[NormedAddCommGroup E]` | `[NormedAddCommGroup E]` | typing | Normed additive group structure needed to write `‖v‖` and `0 : E`. |
| `[NormedSpace ℝ E]` | `[NormedSpace ℝ E]` | typing | Real scalar multiplication structure needed to write `‖v‖ ^ (p - 2) • v`. |
| `p` | `(p : ℝ)` | source | Real exponent $p$ (total in $p$; theorems in `AnalysisBase.Monotone.PowerMap` supply `1 < p`). |
| `v` | `(v : E)` | source | Input vector $v \in E$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `‖v‖ ^ (p - 2) • v`: for $v \neq 0$, $\lVert v \rVert > 0$ so `‖v‖ ^ (p - 2)` is the exact positive real power; for $v = 0$, `r • (0 : E) = 0` (`smul_zero`) for every `r : ℝ`, so `powerMap p 0 = 0` for all `p : ℝ` (including `1 < p < 2` and `p = 2`).
2. **Carrier / type — PASS:**
   - Maps `E → E` on any real normed space `E`, keeping the minimal typeclasses needed for the formula (`InnerProductSpace ℝ E` is introduced only in the monotonicity/inner-product theorems of `AnalysisBase.Monotone.PowerMap`).
3. **Well-defined independently of representatives — PASS:**
   - Canonical total function on `E` with no quotient or representative choice.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the pointwise $p$-power map $v \mapsto \lVert v \rVert^{p - 2} v$ (with value $0$ at $v = 0$), specializing to $t \mapsto \lvert t \rvert^{p - 2} t$ on $\mathbb{R}$ (`powerMap_real`) and the identity at $p = 2$. Every theorem cited in `## Behaviour` (`norm_powerMap`, `inner_powerMap_self`, `inner_powerMap_sub_nonneg`, `inner_powerMap_sub_pos`, `continuous_powerMap`, `powerMap_real`) exists with the exact stated signature in `lean/AnalysisBase/Monotone/PowerMap.lean`.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, integral, division, or `sInf`/`sSup` occurs. Although `0 ^ (p - 2)` relies on `Real.rpow` at zero (`0` for `p ≠ 2`, `1` for `p = 2`), scalar multiplication by `0 : E` always yields `0`, so the value at $v = 0$ is invariant under any real convention for `0 ^ (p - 2)`. For $p \le 1$, the map is discontinuous at $0$ (and unbounded near $0$ for $p < 1$), which `## Fidelity` accurately notes by stating that the properties require $p > 1$ and an inner product.

## Vault note and mechanical `mfg.py coherence` check

- `vault/AnalysisBase/Monotone/Power-Map.md` accurately states the definition, its zero-vector behaviour, the downstream theorems in `AnalysisBase.Monotone.PowerMap`, and its scope (`p > 1` and inner product needed for monotonicity/continuity).
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Map`.
