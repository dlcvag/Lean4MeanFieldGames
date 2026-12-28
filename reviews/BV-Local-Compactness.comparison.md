# Audit comparison: `BV-Local-Compactness`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.2.3, Theorem 5.5 (Compactness, p. 203), combined with §5.2.1, Theorem 5.2 (Lower semicontinuity of variation, p. 199).
- **Premises in source:**
  - $d \in \mathbb{N}$ (dimension of $\mathbb{R}^d$), an open set $\Omega \subseteq \mathbb{R}^d$ (Theorem 5.5 assumes $\Omega$ is open, bounded, with Lipschitz boundary for global $L^1(\Omega)$ convergence; for an arbitrary open set $\Omega$ without boundedness or boundary regularity, the local form concludes $L^1_{\text{loc}}(\Omega)$ convergence on compact subsets $K \subseteq \Omega$).
  - A sequence $\{u_k\}_{k \in \mathbb{N}} \subset BV(\Omega)$ satisfying the uniform global BV bound $\sup_k (\|u_k\|_{L^1(\Omega)} + V_\Omega(u_k)) < \infty$.
- **Conclusion in source:** There exist a function $v \in BV(\Omega)$ and a subsequence $\{u_{\varphi(k)}\}$ ($\varphi : \mathbb{N} \to \mathbb{N}$ strictly increasing) such that $u_{\varphi(k)} \to v$ in $L^1(K)$ for every compact $K \subseteq \Omega$, and by lower semicontinuity $V_\Omega(v) \le \liminf_{k \to \infty} V_\Omega(u_{\varphi(k)})$.

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.bv_local_compactness` in `Challenges.AnalysisBase.BoundedVariation.BoxCompactness`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$ (includes $d = 0$, where `E 0` is a singleton and the statement holds trivially). |
| `{Ω : Set (E d)}` | source | Domain $\Omega \subseteq \mathbb{R}^d$ of the BV functions. |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is an open subset of $\mathbb{R}^d$. |
| `{u : ℕ → E d → ℝ}` | source | Sequence of real-valued functions $u_k$ on $\mathbb{R}^d$ (restricted to $\Omega$). |
| `(hu : ∀ k, MemBV Ω (u k))` | source | Each $u_k$ belongs to $BV(\Omega)$, i.e., `Integrable (u k) (volume.restrict Ω)` and `variation Ω (u k) < ⊤`. |
| `(hbound : (⨆ k, (eLpNorm (u k) 1 (volume.restrict Ω) + variation Ω (u k))) < ⊤)` | source | Uniform global BV norm bound $\sup_k (\|u_k\|_{L^1(\Omega)} + V_\Omega(u_k)) < \infty$ from Evans–Gariepy §5.2.3 Theorem 5.5. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The limit `v` and subsequence index map `φ` depend on `d, Ω, u` (and the sequence's BV bound), with a single `(v, φ)` working simultaneously for all compact `K ⊆ Ω`, matching the source.
- **No junk values or vacuity:**
  - `eLpNorm (u (φ k) - v) 1 (volume.restrict K)` is `ℝ≥0∞`-valued and cannot silently default to `0` on non-integrable functions; moreover both `u (φ k)` and `v` are integrable on `Ω`, hence on every compact `K ⊆ Ω`.
  - `variation Ω` pairs `u` against compactly supported `C¹` vector fields in `Ω`, whose divergence is bounded and compactly supported, so the Bochner integrals are honest for every `Integrable` function.
  - `StrictMono φ` guarantees a genuine subsequence.
- **Note vs. Lean:** The note's Statement and Fidelity section match `bv_local_compactness` faithfully, clearly distinguishing this arbitrary-open-set local compactness theorem from Evans–Gariepy's global Lipschitz-domain Theorem 5.5.

## Coherence warnings

None reported by `mfg.py coherence` for `BV-Local-Compactness`.
