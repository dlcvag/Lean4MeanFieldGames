# Cylinder-First-Order-Lasry-Lions-Pairing: Claude's comparison

Verdict: PASS

A project lemma, tagged `project-lemma`. Its Fidelity section says plainly that GPV prints (1.23) only for classical solutions of the second-order quadratic system, and that this first-order weak identity with general `H₀`, independent `D_pH₀` and signed `L¹` densities has no printed source. I checked the identity (sketch below); it is true, and the integrability hypotheses make every integral genuine.

## Premises from the source, written before reading the Lean

**Gomes–Pimentel–Voskanyan (2016)** (`literature/books/GomesPimentelVoskanyan2016.pdf`).
- (1.18), printed p. 12: `−u_t + H(x, D_x u, m) = 0`, `m_t − div(D_pH m) = 0`, with initial–terminal conditions (1.2): `m(·,0) = m_0`, `u(·,T) = u_T`.
- Theorem 1.3 and its proof, printed p. 13: for classical solutions `(u_k, m_k)` of (1.1)–(1.2) on `T^d × [0,T]` (quadratic Hamiltonian, with diffusion, `F(x, m)` coupling), with `ũ = u₁ − u₂`, `m̃ = m₁ − m₂`, identity (1.23): `d/dt ∫ ũ m̃ = ∫ (m̃/2)(|Du₁|² − |Du₂|²) − ∫ Dũ·(m₁Du₁ − m₂Du₂) − ∫ (F(x,m₁) − F(x,m₂)) m̃`; integrated over `[0, T]` the boundary terms vanish because `m̃(0) = 0` and `ũ(T) = 0`.
- Quantifiers: the identity needs no sign of `m_k` and no relation beyond the equations.

## Comparison

**Source against note.** Integrated over `[0,T]`, (1.23) gives `∫∫ [CF + (−H(Du₁) + H(Du₂)) m̃ + (m₁D_pH(Du₁) − m₂D_pH(Du₂))·Dũ] = 0` for `H = |p|²/2`, `D_pH = p` (the diffusion terms cancel). The note's conclusion is this, with `H₀`, `D_pH₀` general and the continuity equation in weak form. The Fidelity section describes the source and the generalization accurately, including its example showing `D_pH₀` is unrelated to `H₀`.

**Note against Lean.** `cylinderMeasure d T = (Lebesgue on (0,T)) × (Haar on T^d)`; `torusMeasure d` is the normalized Haar measure. `hFP_k` is the weak form of `m_t − div(m D_pH₀(Du_k)) = 0` with initial datum `m₀` and terminal trace `m_k(T,·)`, tested against every `C¹` periodic `φ`, exactly as in the note. `hHJB_k` is the HJ equation with `F(z, m_k(z))` on the right, on `[0,T] × T^d`. The conclusion is the note's displayed integral. The challenge `Challenges.MFG.Uniqueness.TimeDependent` states the same signature verbatim, importing only Mathlib and `Spec/`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | GPV's dimension. |
| `T : ℝ` | source | The horizon; for `T ≤ 0` the cylinder measure is zero and the identity is `0 = 0`, harmless. |
| `H₀ : ℝ × T^d → ℝ^d → ℝ` | ruled (plan.md section 14) | Generalizes `|p|²/2`; the sketch uses no property of `H₀`. |
| `DpH₀ : ℝ × T^d → ℝ^d → ℝ^d` | ruled (plan.md section 14) | Generalizes `D_pH = p`; the sketch uses no relation to `H₀`. |
| `F : ℝ × T^d → ℝ → ℝ` | source | The coupling `F(x, m)` (local, time-dependent case). |
| `u₁ u₂ : C1PeriodicTest d` | source | Classical periodic value functions. |
| `m₁ m₂`, `m₀` | source | The densities and initial datum; no sign is needed. |
| `hm₁_int`, `hm₂_int` | standing | `m_k ∈ L¹`, the minimal meaning of a weak solution; classical densities satisfy it. |
| `hm₀_int`, `hm₁T_int`, `hm₂T_int` | standing | The boundary traces are integrable, so the boundary integrals in `hFP` are genuine. |
| `hDpH₀_top` | standing | The drift is bounded for every `C¹` periodic `u`; true for continuous `D_pH₀`, in particular `D_pH = p`. It keeps `hFP`'s right side a genuine integral. |
| `hT_eq` | source | `u₁(T) = u₂(T) = u_T`. |
| `hHJB₁`, `hHJB₂` | source | (1.18), first-order part. |
| `hFP₁`, `hFP₂` | source | (1.18) transport equation with `m(0) = m₀`, in weak form. |

**Proof sketch, which I checked.** `φ = u₁ − u₂` is a `C1PeriodicTest` with `φ(T,·) = 0`. Subtracting `hFP₂` from `hFP₁` at `φ`, the terminal integrals are `0` and the initial integrals cancel (same `m₀`), so `∫ [(m₁ − m₂) φ_t − Σ_i (m₁ b₁ᵢ − m₂ b₂ᵢ) ∂_iφ] dμ = 0` with `b_k = D_pH₀(Du_k)`; the difference of integrals is the integral of the difference because both integrands are integrable (`m_k ∈ L¹`, `φ_t`, `∂_iφ`, `b_k` bounded). On `(0,T) × T^d`, `hHJB` gives `φ_t = (H₀(Du₁) − F(m₁)) − (H₀(Du₂) − F(m₂))`, so `(m₁ − m₂)φ_t = (m₁ − m₂)(H₀(Du₁) − H₀(Du₂)) − (F(m₁) − F(m₂))(m₁ − m₂)`. The conclusion's integrand is therefore `μ`-a.e. the negative of an integrand whose integral is `0`, hence its integral is `0`.

**Vacuity and junk values.** The derivatives are `fderiv` of `ContDiff ℝ 1` functions, so genuine. The integrals in `hFP` are genuine by the integrability hypotheses, as the Fidelity section explains; the conclusion's integrand is a.e. equal to an integrable function, so its integral is genuine, not a junk `0`. Satisfiable: the note's example (`H₀ = 0`, `D_pH₀ ≡ 1`, `F = 0`, `u_k = 0`, `m_k = m₀ = 1`) satisfies every hypothesis.

**Definitions.** `cylinderMeasure`, `torusMeasure`, `C1PeriodicTest` and its derivatives are concrete; values are independent of the cell representative by periodicity. No `Classical.choose`.

**Constants and witnesses.** None: an exact identity.

**Coherence warnings.** `mfg.py coherence` prints none for this note.
