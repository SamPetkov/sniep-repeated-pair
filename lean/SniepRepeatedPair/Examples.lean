/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import SniepRepeatedPair.SpectralAlgebra
import SniepRepeatedPair.CurvedArc
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Numerical Witnesses and Section 8 Contrasting Example

This file formalizes all concrete examples from `README.md`, `check_examples.py`,
and Sections 7–8 of `paper/main.tex`:
- The open curved arc point `(a, b) = (1/3, -3/4)` (`s = 5/12`, `S = 1/6`) with the
  three pairwise non-permutation-similar weighted five-cycles `C_0`, `C_{1/48}`, `C_{1/24}`
  and their rational diagonally similar partners `R_0`, `R_{1/48}`, `R_{1/24}`, including
  exact characteristic polynomials, power traces for all `k` (in particular `1 ≤ k ≤ 5`),
  diagonal entries, symmetry relation `D^2 R = Rᵀ D^2`, and Loewy–McDonald identification
  of `C_{1/24}`;
- The Section 8 contrasting point `(a, b) = (2/5, -71/100)` lying in the excluded region
  `𝒰` while satisfying Loewy's scalar tests `u > 0`, `v > 0`, the Jin–Ke–Sui residual
  sign `5 + 2b - 7a > 0`, and low trace `S < 1/2`.
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem fin5_val_0 : (0 : Fin 5).val = 0 := rfl
private theorem fin5_val_1 : (1 : Fin 5).val = 1 := rfl
private theorem fin5_val_2 : (2 : Fin 5).val = 2 := rfl
private theorem fin5_val_3 : (3 : Fin 5).val = 3 := rfl
private theorem fin5_val_4 : (4 : Fin 5).val = 4 := rfl

private theorem fin5_mk_add4_0 (h : 0 < 5) : ((⟨0, h⟩ : Fin 5) + 4).val = 4 := rfl
private theorem fin5_mk_add4_1 (h : 1 < 5) : ((⟨1, h⟩ : Fin 5) + 4).val = 0 := rfl
private theorem fin5_mk_add4_2 (h : 2 < 5) : ((⟨2, h⟩ : Fin 5) + 4).val = 1 := rfl
private theorem fin5_mk_add4_3 (h : 3 < 5) : ((⟨3, h⟩ : Fin 5) + 4).val = 2 := rfl
private theorem fin5_mk_add4_4 (h : 4 < 5) : ((⟨4, h⟩ : Fin 5) + 4).val = 3 := rfl

/-! ### Section 7 / README.md explicit witnesses at `(a, b) = (1/3, -3/4)` -/

/-- The concrete point `(a, b) = (1/3, -3/4)` lies on the open curved boundary arc. -/
theorem example_onOpenCurvedArc : OnOpenCurvedArc (1 / 3) (-3 / 4) := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, by norm_num⟩
  · have h5_lt : Real.sqrt 5 < 7 / 3 := by nlinarith
    linarith
  · have h3_gt : 5 / 3 < Real.sqrt 3 := by nlinarith
    linarith

/-- First weighted five-cycle witness `C_0` at `(1/3, -3/4)` (`ξ = 0`). -/
noncomputable def exampleC0 : Matrix (Fin 5) (Fin 5) ℝ := arcCycleMatrix (5 / 12) 0

/-- Second weighted five-cycle witness `C_{1/48}` at `(1/3, -3/4)` (`ξ = S/8 = 1/48`). -/
noncomputable def exampleC1 : Matrix (Fin 5) (Fin 5) ℝ := arcCycleMatrix (5 / 12) (1 / 48)

/-- Third weighted five-cycle witness `C_{1/24}` at `(1/3, -3/4)` (`ξ = S/4 = 1/24`). -/
noncomputable def exampleC2 : Matrix (Fin 5) (Fin 5) ℝ := arcCycleMatrix (5 / 12) (1 / 24)

/-- Rational diagonally similar partner `R_0` for `ξ = 0`. -/
noncomputable def exampleR0 : Matrix (Fin 5) (Fin 5) ℝ := arcRationalMatrix (5 / 12) 0

/-- Rational diagonally similar partner `R_{1/48}` for `ξ = 1/48`. -/
noncomputable def exampleR1 : Matrix (Fin 5) (Fin 5) ℝ := arcRationalMatrix (5 / 12) (1 / 48)

/-- Rational diagonally similar partner `R_{1/24}` for `ξ = 1/24`. -/
noncomputable def exampleR2 : Matrix (Fin 5) (Fin 5) ℝ := arcRationalMatrix (5 / 12) (1 / 24)

/-- Symmetry criterion `D^2 R = Rᵀ D^2` from `README.md` and `check_examples.py` (line 31)
for any `R_ξ` with weight vector `w_i = x_{i-1} x_i`. -/
theorem arcRationalMatrix_detailed_balance (s xi : ℝ) :
    let x := arcWeights s xi
    let w : Fin 5 → ℝ := fun i => x (i + 4) * x i
    ∀ i j : Fin 5, w i * arcRationalMatrix s xi i j = w j * arcRationalMatrix s xi j i := by
  intro x w i j
  fin_cases i <;> fin_cases j <;>
    simp only [w, x, arcWeights, arcRationalMatrix, Matrix.of_apply,
      fin5_mk_add4_0, fin5_mk_add4_1, fin5_mk_add4_2, fin5_mk_add4_3, fin5_mk_add4_4] <;>
    ring

/-- Exact characteristic polynomials of the three rational transition matrices
`R_0`, `R_{1/48}`, `R_{1/24}` at `(1/3, -3/4)`. -/
theorem example_three_rational_charpolys :
    HasRepeatedPairSpectrum exampleR0 1 (1 / 3) (-3 / 4) ∧
    HasRepeatedPairSpectrum exampleR1 1 (1 / 3) (-3 / 4) ∧
    HasRepeatedPairSpectrum exampleR2 1 (1 / 3) (-3 / 4) := by
  have hfac :
      Polynomial.X ^ 2 + Polynomial.C (5 / 12 : ℝ) * Polynomial.X - Polynomial.C (1 / 4 : ℝ) =
      (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) * (Polynomial.X - Polynomial.C (-3 / 4 : ℝ)) := by
    have h1 : Polynomial.C (5 / 12 : ℝ) =
        -(Polynomial.C (1 / 3 : ℝ) + Polynomial.C (-3 / 4 : ℝ)) := by
      rw [← Polynomial.C_add, ← Polynomial.C_neg]; congr 1; norm_num
    have h2 : Polynomial.C (1 / 4 : ℝ) =
        -(Polynomial.C (1 / 3 : ℝ) * Polynomial.C (-3 / 4 : ℝ)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_neg]; congr 1; norm_num
    rw [h1, h2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold HasRepeatedPairSpectrum exampleR0
    rw [arcRationalMatrix_charpoly (by norm_num : (0 : ℝ) < 5 / 12), hfac]
    ring
  · unfold HasRepeatedPairSpectrum exampleR1
    rw [arcRationalMatrix_charpoly (by norm_num : (0 : ℝ) < 5 / 12), hfac]
    ring
  · unfold HasRepeatedPairSpectrum exampleR2
    rw [arcRationalMatrix_charpoly (by norm_num : (0 : ℝ) < 5 / 12), hfac]
    ring

/-- All three explicit witnesses `C_0`, `C_{1/48}`, `C_{1/24}` are symmetric nonnegative
weighted five-cycles with spectrum `(1, 1/3, 1/3, -3/4, -3/4)`. -/
theorem example_three_cycles_realize :
    (IsWeightedFiveCycle exampleC0 ∧ HasRepeatedPairSpectrum exampleC0 1 (1 / 3) (-3 / 4)) ∧
    (IsWeightedFiveCycle exampleC1 ∧ HasRepeatedPairSpectrum exampleC1 1 (1 / 3) (-3 / 4)) ∧
    (IsWeightedFiveCycle exampleC2 ∧ HasRepeatedPairSpectrum exampleC2 1 (1 / 3) (-3 / 4)) := by
  have hs : (-((1 : ℝ) / 3) - (-3 / 4)) = 5 / 12 := by norm_num
  have h0 := arcCycleMatrix_realizes example_onOpenCurvedArc
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ (1 - 2 * (-(1 / 3) - (-3 / 4))) / 2)
  have h1 := arcCycleMatrix_realizes example_onOpenCurvedArc
    (by norm_num : (0 : ℝ) ≤ 1 / 48)
    (by norm_num : (1 / 48 : ℝ) ≤ (1 - 2 * (-(1 / 3) - (-3 / 4))) / 2)
  have h2 := arcCycleMatrix_realizes example_onOpenCurvedArc
    (by norm_num : (0 : ℝ) ≤ 1 / 24)
    (by norm_num : (1 / 24 : ℝ) ≤ (1 - 2 * (-(1 / 3) - (-3 / 4))) / 2)
  dsimp only at h0 h1 h2
  rw [hs] at h0 h1 h2
  exact ⟨⟨h0.1, h0.2.1⟩, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩

/-- Exact power traces `tr(C_ξ^k) = 1 + 2 (1/3)^k + 2 (-3/4)^k` for all `k : ℕ`
(matching `check_examples.py` for `1 ≤ k ≤ 5`). -/
theorem example_three_cycles_power_traces (k : ℕ) :
    (exampleC0 ^ k).trace = 1 + 2 * (1 / 3 : ℝ) ^ k + 2 * (-3 / 4 : ℝ) ^ k ∧
    (exampleC1 ^ k).trace = 1 + 2 * (1 / 3 : ℝ) ^ k + 2 * (-3 / 4 : ℝ) ^ k ∧
    (exampleC2 ^ k).trace = 1 + 2 * (1 / 3 : ℝ) ^ k + 2 * (-3 / 4 : ℝ) ^ k := by
  have h := example_three_cycles_realize
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_pow] using trace_pow_eq_of_repeated_pair h.1.1.1.1 h.1.2 k
  · simpa only [one_pow] using trace_pow_eq_of_repeated_pair h.2.1.1.1.1 h.2.1.2 k
  · simpa only [one_pow] using trace_pow_eq_of_repeated_pair h.2.2.1.1.1 h.2.2.2 k

/-- Exact diagonal entries of the three witnesses (matching `check_examples.py` output):
`C_0`: `(0, 1/12, 0, 0, 1/12)`;
`C_{1/48}`: `(0, 1/16, 1/48, 0, 1/12)`;
`C_{1/24}`: `(0, 1/24, 1/24, 0, 1/12)`. -/
theorem example_three_cycles_diagonals :
    (exampleC0 0 0 = 0 ∧ exampleC0 1 1 = 1 / 12 ∧ exampleC0 2 2 = 0 ∧
      exampleC0 3 3 = 0 ∧ exampleC0 4 4 = 1 / 12) ∧
    (exampleC1 0 0 = 0 ∧ exampleC1 1 1 = 1 / 16 ∧ exampleC1 2 2 = 1 / 48 ∧
      exampleC1 3 3 = 0 ∧ exampleC1 4 4 = 1 / 12) ∧
    (exampleC2 0 0 = 0 ∧ exampleC2 1 1 = 1 / 24 ∧ exampleC2 2 2 = 1 / 24 ∧
      exampleC2 3 3 = 0 ∧ exampleC2 4 4 = 1 / 12) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [exampleC0, arcCycleMatrix, Matrix.of_apply,
        fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [exampleC1, arcCycleMatrix, Matrix.of_apply,
        fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [exampleC2, arcCycleMatrix, Matrix.of_apply,
        fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;> norm_num

/-- The three witnesses `C_0`, `C_{1/48}`, `C_{1/24}` are pairwise not permutation similar. -/
theorem example_three_cycles_pairwise_distinct :
    ¬ IsPermSimilar exampleC0 exampleC1 ∧
    ¬ IsPermSimilar exampleC0 exampleC2 ∧
    ¬ IsPermSimilar exampleC1 exampleC2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsim
    have heq := arcCycleMatrix_not_perm_similar
      (s := 5 / 12) (xi1 := 0) (xi2 := 1 / 48) (by norm_num) (by norm_num) hsim
    norm_num at heq
  · intro hsim
    have heq := arcCycleMatrix_not_perm_similar
      (s := 5 / 12) (xi1 := 0) (xi2 := 1 / 24) (by norm_num) (by norm_num) hsim
    norm_num at heq
  · intro hsim
    have heq := arcCycleMatrix_not_perm_similar
      (s := 5 / 12) (xi1 := 1 / 48) (xi2 := 1 / 24) (by norm_num) (by norm_num) hsim
    norm_num at heq

/-- At `(1/3, -3/4)`, `C_{1/24}` is permutation similar to the Loewy–McDonald matrix
`L(√(11/48))` (Remark 7.3). -/
theorem exampleC2_eq_loewyMcDonald_perm :
    (loewyMcDonaldMatrix (Real.sqrt (11 / 48))).submatrix arcLMPerm arcLMPerm = exampleC2 := by
  have h := loewy_mcdonald_perm_eq_arc_midpoint (s := 5 / 12) (by norm_num)
  dsimp only at h
  have h1 : (1 / 8 : ℝ) + (5 / 12) / 4 = 11 / 48 := by norm_num
  have h2 : (1 - 2 * (5 / 12 : ℝ)) / 4 = 1 / 24 := by norm_num
  simpa only [h1, h2, exampleC2] using h

/-! ### Section 8 contrasting example `(a, b) = (2/5, -71/100)` -/

/-- Loewy's cubic test `u(a, b) = 1 + a^3 + 2 b^3 - (1 + a + 2 b)^3` (Section 8, eq. at
line 1012). -/
noncomputable def loewyU (a b : ℝ) : ℝ := 1 + a ^ 3 + 2 * b ^ 3 - (1 + a + 2 * b) ^ 3

/-- Loewy's cubic test `v(a, b) = 6 (a^3 - b^3 + 2 a^2 b + a^2 - 2 b^2 - b)` (Section 8,
line 1013). -/
noncomputable def loewyV (a b : ℝ) : ℝ := 6 * (a ^ 3 - b ^ 3 + 2 * a ^ 2 * b + a ^ 2 - 2 * b ^ 2 - b)

/-- Section 8 exact verification at `(a, b) = (2/5, -71/100)` (matching `paper/main.tex`
lines 1004–1020 and `check_examples.py` lines 60–63):
- `S = 19/50 > 0` and `S < 1/2`;
- `1 + 4ab = -17/125 < 0` and `1 + a + 2b = -1/50 < 0`, so `¬ criterion (2/5) (-71/100)`
  and `excludedRegion (2/5) (-71/100)`;
- Loewy's tests are positive: `u = 174093/500000 > 0` and `v = 169533/500000 > 0`;
- The Jin–Ke–Sui residual-region quantity is positive: `5 + 2b - 7a = 39/50 > 0`. -/
theorem section8_contrasting_example :
    let a : ℝ := 2 / 5
    let b : ℝ := -71 / 100
    traceS a b = 19 / 50 ∧
    1 + 4 * a * b = -17 / 125 ∧
    1 + a + 2 * b = -1 / 50 ∧
    ¬ criterion a b ∧
    excludedRegion a b ∧
    loewyU a b = 174093 / 500000 ∧
    loewyV a b = 169533 / 500000 ∧
    5 + 2 * b - 7 * a = 39 / 50 ∧
    traceS a b < 1 / 2 := by
  intro a b
  have hS : traceS a b = 19 / 50 := by simp only [traceS, a, b]; norm_num
  have hcurve : 1 + 4 * a * b = -17 / 125 := by simp only [a, b]; norm_num
  have hline : 1 + a + 2 * b = -1 / 50 := by simp only [a, b]; norm_num
  have hnot : ¬ criterion a b := by
    intro h
    rcases h.2 with hc | hl
    · rw [hcurve] at hc; norm_num at hc
    · rw [hline] at hl; norm_num at hl
  have hexcl : excludedRegion a b := by
    have hiff := excluded_region_iff (a := a) (b := b)
      (by simp only [a, b]; norm_num)
      (by simp only [b]; norm_num)
      (by rw [hS]; norm_num)
    exact hiff.mp ⟨by rw [hcurve]; norm_num, by rw [hline]; norm_num⟩
  refine ⟨hS, hcurve, hline, hnot, hexcl, ?_, ?_, ?_, by rw [hS]; norm_num⟩
  · simp only [loewyU, a, b]; norm_num
  · simp only [loewyV, a, b]; norm_num
  · simp only [a, b]; norm_num

end SniepRepeatedPair
