# Proposal: ABGU-UNIQUENESS-MFP

All in namespace `RankingMFPChallenge`, file `UniquenessMFP.lean`.

- `uniqMFP_partialX_congr` / `uniqMFP_partialT_congr`: `f_x`, `f_t` on the closed rectangle depend only on `f` there.
  `(T) {f g} (hfg : EqOn f g (closedRect T)) {z} (hz : z ∈ closedRect T) : partialX T f z = partialX T g z` (resp. `partialT`).
- `uniqMFP_partialX_sub_const` / `uniqMFP_partialT_sub_const`: `partialX T (fun w => u w - c) z = partialX T u z`.
- `uniqMFP_isClassicalMFP_sub_const` (paper l. 661): `(h : IsClassicalMFP T H DpH m₀ mT u m) (c : ℝ) : IsClassicalMFP T H DpH m₀ mT (fun w => u w - c) m`.
- `uniqMFP_reconstructU_congr`: `(H) (hfg : EqOn f g (closedRect T)) (hz : z ∈ closedRect T) : reconstructU T H f z = reconstructU T H g z`.
- `Theorems.uniqueness_mfp` (Corollary 1.3, l. 362): exactly the challenge signature.
