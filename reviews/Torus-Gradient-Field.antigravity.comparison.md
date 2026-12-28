# Fidelity audit: `Torus-Gradient-Field`

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Gradient-Field.md`
- **Lean declaration:** `AnalysisBase.Sobolev.Torus.gradientField` (`lean/AnalysisBase/Spec/Sobolev/TorusGradientField.lean:32–34`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Fingerprint:** `380cf8c65f282ca5647c679b77b5b1a9c5d13def25304eb9601198f2b0e59f49`
- **Source:** Standard weak gradient vector field on $W^{1,p}(\mathbb{T}^d)$ (no separate textbook source beyond `Torus-Sobolev-Space`; moved unchanged into `Spec/` on 12 December 2026 per `docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In the standard periodic Sobolev setting (`plan.md` section 14):
- Let $d \in \mathbb{N}$ be the spatial dimension and $1 \le p \le \infty$.
- For $u \in W^{1,p}(\mathbb{T}^d)$ with weak partial derivatives $\partial_1 u, \dots, \partial_d u \in L^p(\mathbb{T}^d)$ (with respect to normalized Haar measure on $\mathbb{T}^d$), the weak gradient field is the $\mathbb{R}^d$-valued field $x \mapsto (\partial_1 u(x), \dots, \partial_d u(x)) \in \mathbb{R}^d$ equipped with the Euclidean norm, uniquely determined up to a.e. equality on $\mathbb{T}^d$ and belonging to $L^p(\mathbb{T}^d; \mathbb{R}^d)$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Sobolev.Torus.gradientField` (`lean/AnalysisBase/Spec/Sobolev/TorusGradientField.lean:32–34`) is listed below (`W1p d p` is the already-audited specification submodule `weakGradientGraph d p` of `Lp × (Fin d → Lp)`):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Torus and Euclidean dimension $d$ (includes $d = 0$, where `EuclideanSpace ℝ (Fin 0)` is trivial and the field is identically `0`). |
| `p` | `{p : ℝ≥0∞}` | source | Integrability exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `[Fact (1 ≤ p)]` | source | Exponent condition $1 \le p$, also supplying the Mathlib typeclass required by `W1p d p`. |
| `u` | `(u : W1p d p)` | source | Periodic Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `fun x => WithLp.toLp 2 (fun i => gradient i u x)` assembles the $d$ coordinate weak derivatives `gradient i u : Lp ℝ p (torusMeasure d)` (`lean/AnalysisBase/Spec/Sobolev/Torus.lean:54–57`) into a vector in `EuclideanSpace ℝ (Fin d)` (i.e. `WithLp 2 (Fin d → ℝ)`, carrying the Euclidean $\ell^2$ norm).
2. **Carrier / type — PASS:**
   - Maps `W1p d p` to `UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` (the Euclidean-normed vector field on the normalized torus), while `AnalysisBase.Sobolev.Torus.gradientLp` (`lean/AnalysisBase/Sobolev/Torus.lean:152–154`) provides the corresponding `Lp (EuclideanSpace ℝ (Fin d)) p (torusMeasure d)` class.
3. **Well-defined independently of representatives — PASS (up to a.e. equality, as disclosed):**
   - `gradientField` takes an element `u : W1p d p` (not a raw representative), so each coordinate class `gradient i u : Lp ℝ p (torusMeasure d)` is uniquely determined. Because `Fin d` is finite, replacing any coordinate by another representative that agrees $\mu$-a.e. changes `gradientField u` only on a finite union of null sets, hence leaves its $\mu$-a.e. equivalence class invariant.
   - `vault/AnalysisBase/Sobolev/Torus-Gradient-Field.md` (`summary` and `## Statement`, line 19) explicitly discloses that `gradientField u` uses the fixed `Lp` representatives of $\partial_i u$ and that two choices of representatives agree almost everywhere.
4. **Characterizes what the source means — PASS:**
   - Exact Euclidean weak gradient representative $Du(x) = (\partial_1 u(x), \dots, \partial_d u(x)) \in \mathbb{R}^d$ for $u \in W^{1,p}(\mathbb{T}^d)$, matching `memLp_gradientField` (`lean/AnalysisBase/Sobolev/Torus.lean:147–149`) and `norm_gradient_le_gradientLp` (`lean/AnalysisBase/Sobolev/Torus.lean:157–162`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Uses Mathlib's `Lp` `CoeFun` (`AEEqFun` representative via `Quotient.out`, hence choice on null sets) to produce a pointwise function; no other `Classical.choose`, integral, or `sInf`/`sSup` appears. Since every representative of `gradient i u` agrees $\mu$-a.e. and `Fin d` is finite, the choice affects only a null set, is transparently documented in the docstring and note, and disappears under integration or `.toLp` (e.g., `gradientLp` and `Torus-Isotropic-Regularizer`).

## Vault note and mechanical `mfg.py coherence` check

- `vault/AnalysisBase/Sobolev/Torus-Gradient-Field.md` matches the Lean signature, links `[[Torus-Sobolev-Space]]` and `[[Torus-Measure]]`, accurately describes representative dependence, and cites the exact theorems `memLp_gradientField` and `norm_gradient_le_gradientLp` in `AnalysisBase.Sobolev.Torus`.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Torus-Gradient-Field`.
