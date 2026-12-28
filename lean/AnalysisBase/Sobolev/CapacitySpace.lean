/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.CapacitySpace.Basic
import AnalysisBase.Sobolev.CapacitySpace.Lattice
import AnalysisBase.Sobolev.CapacitySpace.CountableSup

/-!
# The Homogeneous Sobolev Capacity Space $K^p$

This file defines the space $K^p(\mathbb{R}^n)$ for $1 \le p < n$ used to define $p$-capacity in
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(`evansgariepy2015`), Section 4.7.1, and proves its core properties:

- `AnalysisBase.Sobolev.HasWeakGradient`: weak gradient on `EuclideanSpace ℝ (Fin n)` tested
  against compactly supported $C^1$ functions.
- `AnalysisBase.Sobolev.InCapacitySpace` (Definition 4.9, printed p. 171): membership in
  $K^p = \{f : \mathbb{R}^n \to \mathbb{R} \mid f \ge 0,\; f \in L^{p^*}(\mathbb{R}^n),\;
  Df \in L^p(\mathbb{R}^n; \mathbb{R}^n)\}$ with $p^* = np / (n - p)$.
- `AnalysisBase.Sobolev.inCapacitySpace_gagliardo_nirenberg` (Theorem 4.12(ii), printed p. 172):
  $\|f\|_{L^{p^*}(\mathbb{R}^n)} \le C_1 \|Df\|_{L^p(\mathbb{R}^n)}$ for $f \in K^p$.
- `AnalysisBase.Sobolev.inCapacitySpace_max` and `AnalysisBase.Sobolev.inCapacitySpace_min`
  (Theorem 4.13(i), printed p. 172): closure under binary `max` and `min`, with explicit weak
  gradients.
- `AnalysisBase.Sobolev.inCapacitySpace_min_const` (Theorem 4.13(ii), printed p. 173): closure
  under truncation `min f t` for $t \ge 0$.
- `AnalysisBase.Sobolev.inCapacitySpace_iSup` (Theorem 4.13(iii), printed p. 173): closure under
  countable suprema with $L^p$-dominated gradients.

This module is an umbrella that imports its pieces, in `AnalysisBase/Sobolev/CapacitySpace/`:

* `Basic`: Definitions and the Gagliardo–Nirenberg–Sobolev inequality
* `Lattice`: Lattice operations
* `CountableSup`: Countable suprema
-/
