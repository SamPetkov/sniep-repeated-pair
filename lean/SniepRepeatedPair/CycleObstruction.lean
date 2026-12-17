/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import SniepRepeatedPair.SpectralAlgebra
import SniepRepeatedPair.SupportReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Weighted-Cycle Obstruction (Section 4)

This file formalizes Section 4 of `paper/main.tex`:
- Lemma 4.1 (`lem:cycle-cone`): `cycle_cone_nonneg`, `cycle_cone_pos_of_exists_neg`,
  and the equality classification `cycle_cone_eq_zero_classification` used in Theorem 7.2;
- Lemma 4.2 (`lem:weighted-cycle`): `weighted_cycle_bound` proving `4 a t ≤ l^2` for
  every symmetric nonnegative weighted five-cycle with spectrum `(l, a, a, -t, -t)`
  (`l > t > a > 0`) and positive unit Perron vector;
- The structural parametrization `weighted_cycle_identities` recovering all diagonals
  and squared edge weights from `x_i = l/2 - y_i`, used directly in Theorem 7.2.
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem cycle_cone_pos_aux {y0 y1 y2 y3 y4 : ℝ}
    (h0 : 0 ≤ y0 + y2) (h1 : 0 ≤ y1 + y3) (h2 : 0 ≤ y2 + y4)
    (h3 : 0 ≤ y3 + y0) (h4 : 0 ≤ y4 + y1)
    (hneg : y0 < 0) :
    0 < y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0 := by
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  by_cases hy1 : y1 < 0
  · by_cases hy4 : y4 < 0
    · linarith
    · have hy4_nn : 0 ≤ y4 := le_of_not_gt hy4
      have hid : y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0 =
          (-y0) * (-y1) + y2 * (y3 + y1) + y4 * (y3 + y0) := by ring
      rw [hid]
      nlinarith
  · have hy1_nn : 0 ≤ y1 := le_of_not_gt hy1
    by_cases hy4 : y4 < 0
    · have hid : y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0 =
          (-y0) * (-y4) + y3 * (y2 + y4) + y1 * (y2 + y0) := by ring
      rw [hid]
      nlinarith
    · have hy4_nn : 0 ≤ y4 := le_of_not_gt hy4
      have hid : y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0 =
          y1 * (y2 + y0) + y4 * (y3 + y0) + y2 * y3 := by ring
      rw [hid]
      nlinarith

/-- Lemma 4.1 (`lem:cycle-cone`), strictness clause:
if `y_i + y_{i+2} ≥ 0` for all `i : Fin 5` and some `y_i < 0`, then
`∑ i : Fin 5, y_i * y_{i+1} > 0`. -/
theorem cycle_cone_pos_of_exists_neg {y : Fin 5 → ℝ}
    (hy : ∀ i : Fin 5, 0 ≤ y i + y (i + 2))
    (hneg : ∃ i : Fin 5, y i < 0) :
    0 < ∑ i : Fin 5, y i * y (i + 1) := by
  have h0 : 0 ≤ y 0 + y 2 := hy 0
  have h1 : 0 ≤ y 1 + y 3 := hy 1
  have h2 : 0 ≤ y 2 + y 4 := hy 2
  have h3 : 0 ≤ y 3 + y 0 := hy 3
  have h4 : 0 ≤ y 4 + y 1 := hy 4
  rw [Fin.sum_univ_five]
  change 0 < y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 + y 4 * y 0
  rcases hneg with ⟨k, hk⟩
  fin_cases k
  · exact cycle_cone_pos_aux h0 h1 h2 h3 h4 hk
  · have h := cycle_cone_pos_aux h1 h2 h3 h4 h0 hk
    linarith
  · have h := cycle_cone_pos_aux h2 h3 h4 h0 h1 hk
    linarith
  · have h := cycle_cone_pos_aux h3 h4 h0 h1 h2 hk
    linarith
  · have h := cycle_cone_pos_aux h4 h0 h1 h2 h3 hk
    linarith

/-- Lemma 4.1 (`lem:cycle-cone`), nonnegativity clause:
if `y_i + y_{i+2} ≥ 0` for all `i : Fin 5`, then `∑ i : Fin 5, y_i * y_{i+1} ≥ 0`. -/
theorem cycle_cone_nonneg {y : Fin 5 → ℝ}
    (hy : ∀ i : Fin 5, 0 ≤ y i + y (i + 2)) :
    0 ≤ ∑ i : Fin 5, y i * y (i + 1) := by
  by_cases hneg : ∃ i : Fin 5, y i < 0
  · exact (cycle_cone_pos_of_exists_neg hy hneg).le
  · refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · by_contra hlt
      exact hneg ⟨i, lt_of_not_ge hlt⟩
    · by_contra hlt
      exact hneg ⟨i + 1, lt_of_not_ge hlt⟩

/-- Equality characterization for Lemma 4.1 (used in Theorem 7.2):
if `y_i + y_{i+2} ≥ 0` for all `i` and `∑ i, y_i * y_{i+1} = 0`, then every `y_i ≥ 0`
and after a cyclic shift `k : Fin 5`, `y (k + 1) = y (k + 3) = y (k + 4) = 0`. -/
theorem cycle_cone_eq_zero_classification {y : Fin 5 → ℝ}
    (hy : ∀ i : Fin 5, 0 ≤ y i + y (i + 2))
    (hsum : ∑ i : Fin 5, y i * y (i + 1) = 0) :
    (∀ i : Fin 5, 0 ≤ y i) ∧
    ∃ k : Fin 5, y (k + 1) = 0 ∧ y (k + 3) = 0 ∧ y (k + 4) = 0 := by
  have hnn : ∀ i : Fin 5, 0 ≤ y i := by
    intro i
    by_contra hlt
    have hpos := cycle_cone_pos_of_exists_neg hy ⟨i, lt_of_not_ge hlt⟩
    linarith
  have hprod : ∀ i : Fin 5, y i * y (i + 1) = 0 := by
    intro i
    have hle : y i * y (i + 1) ≤ ∑ j : Fin 5, y j * y (j + 1) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hnn j) (hnn (j + 1))) (Finset.mem_univ i)
    exact le_antisymm (by linarith) (mul_nonneg (hnn i) (hnn (i + 1)))
  have hp0 : y 0 * y 1 = 0 := hprod 0
  have hp1 : y 1 * y 2 = 0 := hprod 1
  have hp2 : y 2 * y 3 = 0 := hprod 2
  have hp3 : y 3 * y 4 = 0 := hprod 3
  have hp4 : y 4 * y 0 = 0 := hprod 4
  refine ⟨hnn, ?_⟩
  by_cases h0 : y 0 = 0
  · by_cases h1 : y 1 = 0
    · by_cases h2 : y 2 = 0
      · rcases mul_eq_zero.mp hp3 with h3 | h4
        · exact ⟨4, h0, h2, h3⟩
        · exact ⟨1, h2, h4, h0⟩
      · have h3 : y 3 = 0 := (mul_eq_zero.mp hp2).resolve_left h2
        exact ⟨2, h3, h0, h1⟩
    · have h2 : y 2 = 0 := (mul_eq_zero.mp hp1).resolve_left h1
      by_cases h3 : y 3 = 0
      · exact ⟨4, h0, h2, h3⟩
      · have h4 : y 4 = 0 := (mul_eq_zero.mp hp3).resolve_left h3
        exact ⟨1, h2, h4, h0⟩
  · have h1 : y 1 = 0 := (mul_eq_zero.mp hp0).resolve_left h0
    have h4 : y 4 = 0 := (mul_eq_zero.mp hp4).resolve_right h0
    by_cases h2 : y 2 = 0
    · exact ⟨3, h4, h1, h2⟩
    · have h3 : y 3 = 0 := (mul_eq_zero.mp hp2).resolve_left h2
      exact ⟨0, h1, h3, h4⟩

/-- Structural equations for a symmetric nonnegative weighted five-cycle `A` with
spectrum `(l, a, a, -t, -t)` and positive unit Perron vector `v` (proof of Lemma 4.2,
eqs. (10)–(13)): extracts positive parameters `x : Fin 5 → ℝ` and `y i = l/2 - x i`
satisfying all cycle identities. -/
theorem weighted_cycle_identities {A : Matrix (Fin 5) (Fin 5) ℝ} {l a t : ℝ}
    {v : Fin 5 → ℝ}
    (hC : IsWeightedFiveCycle A)
    (hSpec : HasRepeatedPairSpectrum A l a (-t))
    (hl : t < l) (hat : a < t) (ha : 0 < a)
    (hv_pos : ∀ i : Fin 5, 0 < v i)
    (hv_unit : ∑ i : Fin 5, v i ^ 2 = 1)
    (hv_eig : A.mulVec v = l • v) :
    let s : ℝ := t - a
    let c : ℝ := (l - a) * (l + t)
    ∃ x : Fin 5 → ℝ,
      (∀ i : Fin 5, 0 < x i) ∧
      (∀ i : Fin 5, A i i = l - x (i + 1) - x (i + 3)) ∧
      (∀ i : Fin 5, A i (i + 1) = Real.sqrt (x (i + 4) * x (i + 1))) ∧
      (∀ i : Fin 5, v (i + 1) ^ 2 = x i * x (i + 1) / c) ∧
      (∑ i : Fin 5, x i = 2 * l + s) ∧
      (∑ i : Fin 5, x i * x (i + 1) = c) ∧
      (∀ i : Fin 5, 0 ≤ (l / 2 - x i) + (l / 2 - x (i + 2))) ∧
      (∑ i : Fin 5, (l / 2 - x i) * (l / 2 - x (i + 1)) = l ^ 2 / 4 - a * t) := by
  intro s c
  have hsym := Matrix.IsSymm.ext_iff.mp hC.1.1
  have hc_pos : 0 < c := mul_pos (by linarith) (by linarith)
  have hquad := quadratic_spectral_identity hC.1.1 hSpec hv_eig hv_unit
  -- Entrywise form of A^2 + s A - a t I = c v vᵀ.
  have hq_entry : ∀ i j : Fin 5,
      (A ^ 2) i j + s * A i j - a * t * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j =
        c * (v i * v j) := by
    intro i j
    have h := congrFun (congrFun hquad i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul] at h
    calc (A ^ 2) i j + s * A i j - a * t * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j
        = (A ^ 2) i j - (a + -t) * A i j + a * -t * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j := by
          simp only [s]; ring
      _ = (l - a) * (l - -t) * (v i * v j) := h
      _ = c * (v i * v j) := by simp only [c]; ring
  -- Zero entries at distance two in both directions.
  have hzero2 : ∀ i : Fin 5, A i (i + 2) = 0 := fun i => (hC.2 i).2
  have hzero3 : ∀ i : Fin 5, A i (i + 3) = 0 := by
    intro i
    have hstep : (i + 3) + 2 = i := by fin_cases i <;> rfl
    calc A i (i + 3) = A (i + 3) i := hsym (i + 3) i
      _ = A (i + 3) ((i + 3) + 2) := by rw [hstep]
      _ = 0 := hzero2 (i + 3)
  have hsym_edge : ∀ i : Fin 5, A i (i + 4) = A (i + 4) ((i + 4) + 1) := by
    intro i
    have hstep : (i + 4) + 1 = i := by fin_cases i <;> rfl
    calc A i (i + 4) = A (i + 4) i := hsym (i + 4) i
      _ = A (i + 4) ((i + 4) + 1) := by rw [hstep]
  -- Distance-two entry of A^2 is A i (i+1) * A (i+1) (i+2).
  have hA2_dist2 : ∀ i : Fin 5,
      (A ^ 2) i (i + 2) = A i (i + 1) * A (i + 1) (i + 2) := by
    intro i
    rw [sq, Matrix.mul_apply, Fin.sum_univ_five]
    have h02 : A 0 2 = 0 := hzero2 0; have h13 : A 1 3 = 0 := hzero2 1
    have h24 : A 2 4 = 0 := hzero2 2; have h30 : A 3 0 = 0 := hzero2 3
    have h41 : A 4 1 = 0 := hzero2 4
    have h03 : A 0 3 = 0 := hzero3 0; have h14 : A 1 4 = 0 := hzero3 1
    have h20 : A 2 0 = 0 := hzero3 2; have h31 : A 3 1 = 0 := hzero3 3
    have h42 : A 4 2 = 0 := hzero3 4
    fin_cases i
    · change A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2 + A 0 3 * A 3 2 + A 0 4 * A 4 2 =
          A 0 1 * A 1 2
      rw [h02, h03, h42]; ring
    · change A 1 0 * A 0 3 + A 1 1 * A 1 3 + A 1 2 * A 2 3 + A 1 3 * A 3 3 + A 1 4 * A 4 3 =
          A 1 2 * A 2 3
      rw [h13, h14, h03]; ring
    · change A 2 0 * A 0 4 + A 2 1 * A 1 4 + A 2 2 * A 2 4 + A 2 3 * A 3 4 + A 2 4 * A 4 4 =
          A 2 3 * A 3 4
      rw [h24, h20, h14]; ring
    · change A 3 0 * A 0 0 + A 3 1 * A 1 0 + A 3 2 * A 2 0 + A 3 3 * A 3 0 + A 3 4 * A 4 0 =
          A 3 4 * A 4 0
      rw [h30, h31, h20]; ring
    · change A 4 0 * A 0 1 + A 4 1 * A 1 1 + A 4 2 * A 2 1 + A 4 3 * A 3 1 + A 4 4 * A 4 1 =
          A 4 0 * A 0 1
      rw [h41, h42, h31]; ring
  -- Distance-two identity: w_i * w_{i+1} = c * v_i * v_{i+2}.
  have hdist2 : ∀ i : Fin 5,
      A i (i + 1) * A (i + 1) (i + 2) = c * (v i * v (i + 2)) := by
    intro i
    have hne : i ≠ i + 2 := by fin_cases i <;> decide
    have h := hq_entry i (i + 2)
    simp only [hA2_dist2 i, hzero2 i, Matrix.one_apply, if_neg hne,
      mul_zero, add_zero, sub_zero] at h
    exact h
  -- Define r_i and x_i = c / r_i.
  let w : Fin 5 → ℝ := fun i => A i (i + 1)
  have hw_pos : ∀ i : Fin 5, 0 < w i := fun i => (hC.2 i).1
  let r : Fin 5 → ℝ := fun i => w i / (v i * v (i + 1))
  have hr_pos : ∀ i : Fin 5, 0 < r i := fun i =>
    div_pos (hw_pos i) (mul_pos (hv_pos i) (hv_pos (i + 1)))
  let x : Fin 5 → ℝ := fun i => c / r i
  have hx_pos : ∀ i : Fin 5, 0 < x i := fun i => div_pos hc_pos (hr_pos i)
  -- Eq. (11): v_{i+1}^2 = x_i * x_{i+1} / c.
  have hpi : ∀ i : Fin 5, v (i + 1) ^ 2 = x i * x (i + 1) / c := by
    intro i
    have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> rfl
    have hwi : w i * w (i + 1) = c * (v i * v (i + 2)) := by
      simpa only [w, h12] using hdist2 i
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have hvi1 : v (i + 1) ≠ 0 := (hv_pos (i + 1)).ne'
    have hvi2 : v (i + 2) ≠ 0 := (hv_pos (i + 2)).ne'
    have hwi_ne : w i ≠ 0 := (hw_pos i).ne'
    have hwi1_ne : w (i + 1) ≠ 0 := (hw_pos (i + 1)).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have h1 : x i * w i = c * (v i * v (i + 1)) := by
      simp only [x, r]
      field_simp [hvi, hvi1, hwi_ne]
    have h2 : x (i + 1) * w (i + 1) = c * (v (i + 1) * v (i + 2)) := by
      simp only [x, r, h12]
      field_simp [hvi1, hvi2, hwi1_ne]
    have hmul : (w i * w (i + 1) * c) * v (i + 1) ^ 2 =
        (w i * w (i + 1) * c) * (x i * x (i + 1) / c) := by
      calc (w i * w (i + 1) * c) * v (i + 1) ^ 2
          = c * (w i * w (i + 1)) * v (i + 1) ^ 2 := by ring
        _ = c * (c * (v i * v (i + 2))) * v (i + 1) ^ 2 := by rw [hwi]
        _ = (c * (v i * v (i + 1))) * (c * (v (i + 1) * v (i + 2))) := by ring
        _ = (x i * w i) * (x (i + 1) * w (i + 1)) := by rw [← h1, ← h2]
        _ = (w i * w (i + 1) * c) * (x i * x (i + 1) / c) := by
            field_simp [hc_ne]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hwi_ne hwi1_ne) hc_ne) hmul
  -- Sum of adjacent products: ∑ x_i x_{i+1} = c.
  have hsum_prod : ∑ i : Fin 5, x i * x (i + 1) = c := by
    have hterm : ∀ i : Fin 5, x i * x (i + 1) = c * v (i + 1) ^ 2 := by
      intro i
      have hc_ne : c ≠ 0 := hc_pos.ne'
      rw [hpi i]
      field_simp [hc_ne]
    have hshift : ∑ i : Fin 5, v (i + 1) ^ 2 = ∑ i : Fin 5, v i ^ 2 := by
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      change v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 0 ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2
      ring
    calc ∑ i : Fin 5, x i * x (i + 1)
        = ∑ i : Fin 5, c * v (i + 1) ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
      _ = c * ∑ i : Fin 5, v (i + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = c * 1 := by rw [hshift, hv_unit]
      _ = c := mul_one c
  -- Eq. (12): diagonal formula A i i = l - x (i + 1) - x (i + 3).
  have hdiag : ∀ i : Fin 5, A i i = l - x (i + 1) - x (i + 3) := by
    intro i
    have heig_i : A i i * v i + w i * v (i + 1) + w (i + 4) * v (i + 4) = l * v i := by
      have h02 : A 0 2 = 0 := hzero2 0; have h13 : A 1 3 = 0 := hzero2 1
      have h24 : A 2 4 = 0 := hzero2 2; have h30 : A 3 0 = 0 := hzero2 3
      have h41 : A 4 1 = 0 := hzero2 4
      have h03 : A 0 3 = 0 := hzero3 0; have h14 : A 1 4 = 0 := hzero3 1
      have h20 : A 2 0 = 0 := hzero3 2; have h31 : A 3 1 = 0 := hzero3 3
      have h42 : A 4 2 = 0 := hzero3 4
      have hs0 : A 0 4 = A 4 0 := hsym_edge 0; have hs1 : A 1 0 = A 0 1 := hsym_edge 1
      have hs2 : A 2 1 = A 1 2 := hsym_edge 2; have hs3 : A 3 2 = A 2 3 := hsym_edge 3
      have hs4 : A 4 3 = A 3 4 := hsym_edge 4
      fin_cases i
      · change A 0 0 * v 0 + A 0 1 * v 1 + A 4 0 * v 4 = l * v 0
        have h := congrFun hv_eig 0
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h
        rw [h02, h03, hs0] at h; linarith
      · change A 1 1 * v 1 + A 1 2 * v 2 + A 0 1 * v 0 = l * v 1
        have h := congrFun hv_eig 1
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h
        rw [h13, h14, hs1] at h; linarith
      · change A 2 2 * v 2 + A 2 3 * v 3 + A 1 2 * v 1 = l * v 2
        have h := congrFun hv_eig 2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h
        rw [h24, h20, hs2] at h; linarith
      · change A 3 3 * v 3 + A 3 4 * v 4 + A 2 3 * v 2 = l * v 3
        have h := congrFun hv_eig 3
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h
        rw [h30, h31, hs3] at h; linarith
      · change A 4 4 * v 4 + A 4 0 * v 0 + A 3 4 * v 3 = l * v 4
        have h := congrFun hv_eig 4
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at h
        rw [h41, h42, hs4] at h; linarith
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have hvi1 : v (i + 1) ≠ 0 := (hv_pos (i + 1)).ne'
    have hvi4 : v (i + 4) ≠ 0 := (hv_pos (i + 4)).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hterm1 : w i * v (i + 1) = x (i + 1) * v i := by
      have h1 : x i * w i = c * (v i * v (i + 1)) := by
        simp only [x, r]
        field_simp [hvi, hvi1, (hw_pos i).ne']
      have h2 : c * v (i + 1) ^ 2 = x i * x (i + 1) := by
        rw [hpi i]; field_simp [hc_ne]
      have hxi_ne : x i ≠ 0 := (hx_pos i).ne'
      have h3 : x i * (w i * v (i + 1)) = x i * (x (i + 1) * v i) := by
        calc x i * (w i * v (i + 1))
            = (x i * w i) * v (i + 1) := by ring
          _ = (c * (v i * v (i + 1))) * v (i + 1) := by rw [h1]
          _ = (c * v (i + 1) ^ 2) * v i := by ring
          _ = (x i * x (i + 1)) * v i := by rw [h2]
          _ = x i * (x (i + 1) * v i) := by ring
      exact mul_left_cancel₀ hxi_ne h3
    have hterm2 : w (i + 4) * v (i + 4) = x (i + 3) * v i := by
      have h41 : (i + 4) + 1 = i := by fin_cases i <;> rfl
      have h31 : (i + 3) + 1 = i + 4 := by fin_cases i <;> rfl
      have h1 : x (i + 4) * w (i + 4) = c * (v (i + 4) * v i) := by
        simp only [x, r, h41]
        field_simp [hvi4, hvi, (hw_pos (i + 4)).ne']
      have h2 : c * v (i + 4) ^ 2 = x (i + 3) * x (i + 4) := by
        have h := hpi (i + 3)
        rw [h31] at h
        rw [h]; field_simp [hc_ne]
      have hxi4_ne : x (i + 4) ≠ 0 := (hx_pos (i + 4)).ne'
      have h3 : x (i + 4) * (w (i + 4) * v (i + 4)) = x (i + 4) * (x (i + 3) * v i) := by
        calc x (i + 4) * (w (i + 4) * v (i + 4))
            = (x (i + 4) * w (i + 4)) * v (i + 4) := by ring
          _ = (c * (v (i + 4) * v i)) * v (i + 4) := by rw [h1]
          _ = (c * v (i + 4) ^ 2) * v i := by ring
          _ = (x (i + 3) * x (i + 4)) * v i := by rw [h2]
          _ = x (i + 4) * (x (i + 3) * v i) := by ring
      exact mul_left_cancel₀ hxi4_ne h3
    rw [hterm1, hterm2] at heig_i
    have hmul : A i i * v i = (l - x (i + 1) - x (i + 3)) * v i := by
      have hdist : (l - x (i + 1) - x (i + 3)) * v i =
          l * v i - x (i + 1) * v i - x (i + 3) * v i := by ring
      linarith
    exact mul_right_cancel₀ hvi hmul
  -- Edge weight formula: w_i = sqrt (x_{i-1} * x_{i+1}).
  have hedge : ∀ i : Fin 5, A i (i + 1) = Real.sqrt (x (i + 4) * x (i + 1)) := by
    intro i
    have h41 : (i + 4) + 1 = i := by fin_cases i <;> rfl
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have hvi1 : v (i + 1) ≠ 0 := (hv_pos (i + 1)).ne'
    have hwi_ne : w i ≠ 0 := (hw_pos i).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hxi_ne : x i ≠ 0 := (hx_pos i).ne'
    have h1 : x i * w i = c * (v i * v (i + 1)) := by
      simp only [x, r]
      field_simp [hvi, hvi1, hwi_ne]
    have hpi_i : c * v i ^ 2 = x (i + 4) * x i := by
      have h := hpi (i + 4)
      rw [h41] at h
      rw [h]; field_simp [hc_ne]
    have hpi_i1 : c * v (i + 1) ^ 2 = x i * x (i + 1) := by
      rw [hpi i]; field_simp [hc_ne]
    have hsq : w i ^ 2 = x (i + 4) * x (i + 1) := by
      have hmul : x i ^ 2 * w i ^ 2 = x i ^ 2 * (x (i + 4) * x (i + 1)) := by
        calc x i ^ 2 * w i ^ 2
            = (x i * w i) ^ 2 := by ring
          _ = (c * (v i * v (i + 1))) ^ 2 := by rw [h1]
          _ = (c * v i ^ 2) * (c * v (i + 1) ^ 2) := by ring
          _ = (x (i + 4) * x i) * (x i * x (i + 1)) := by rw [hpi_i, hpi_i1]
          _ = x i ^ 2 * (x (i + 4) * x (i + 1)) := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hxi_ne) hmul
    calc A i (i + 1) = w i := rfl
      _ = Real.sqrt (w i ^ 2) := (Real.sqrt_sq (hw_pos i).le).symm
      _ = Real.sqrt (x (i + 4) * x (i + 1)) := by rw [hsq]
  -- Eq. (13): ∑ x_i = 2 l + s.
  have hsum_x : ∑ i : Fin 5, x i = 2 * l + s := by
    have htr : ∑ i : Fin 5, A i i = l - 2 * s := by
      have h := trace_eq_of_repeated_pair hC.1.1 hSpec
      simp only [Matrix.trace, Matrix.diag] at h
      simp only [s]
      linarith
    have hsum_d : ∑ i : Fin 5, A i i = 5 * l - 2 * ∑ i : Fin 5, x i := by
      have h0 : A 0 0 = l - x 1 - x 3 := hdiag 0
      have h1 : A 1 1 = l - x 2 - x 4 := hdiag 1
      have h2 : A 2 2 = l - x 3 - x 0 := hdiag 2
      have h3 : A 3 3 = l - x 4 - x 1 := hdiag 3
      have h4 : A 4 4 = l - x 0 - x 2 := hdiag 4
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      linarith
    linarith
  -- Cone constraints y_j + y_{j+2} ≥ 0 and quadratic sum ∑ y_i y_{i+1} = l^2 / 4 - a t.
  have hy_cone : ∀ i : Fin 5, 0 ≤ (l / 2 - x i) + (l / 2 - x (i + 2)) := by
    intro i
    have hprev : (i + 4) + 1 = i := by fin_cases i <;> rfl
    have hprev3 : (i + 4) + 3 = i + 2 := by fin_cases i <;> rfl
    have hd := hdiag (i + 4)
    rw [hprev, hprev3] at hd
    have hnn := hC.1.2 (i + 4) (i + 4)
    linarith
  have hy_sum : ∑ i : Fin 5, (l / 2 - x i) * (l / 2 - x (i + 1)) = l ^ 2 / 4 - a * t := by
    rw [Fin.sum_univ_five]
    rw [Fin.sum_univ_five] at hsum_x hsum_prod
    change (l / 2 - x 0) * (l / 2 - x 1) + (l / 2 - x 1) * (l / 2 - x 2) +
        (l / 2 - x 2) * (l / 2 - x 3) + (l / 2 - x 3) * (l / 2 - x 4) +
        (l / 2 - x 4) * (l / 2 - x 0) = l ^ 2 / 4 - a * t
    change x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0 = c at hsum_prod
    have h_expand :
        (l / 2 - x 0) * (l / 2 - x 1) + (l / 2 - x 1) * (l / 2 - x 2) +
        (l / 2 - x 2) * (l / 2 - x 3) + (l / 2 - x 3) * (l / 2 - x 4) +
        (l / 2 - x 4) * (l / 2 - x 0) =
        5 * l ^ 2 / 4 - l * (x 0 + x 1 + x 2 + x 3 + x 4) +
        (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) := by ring
    rw [h_expand, hsum_x, hsum_prod]
    simp only [s, c]
    ring
  exact ⟨x, hx_pos, hdiag, hedge, hpi, hsum_x, hsum_prod, hy_cone, hy_sum⟩

/-- Lemma 4.2 (`lem:weighted-cycle`):
any symmetric nonnegative `5 × 5` matrix with weighted five-cycle support, spectrum
`(l, a, a, -t, -t)` (`l > t > a > 0`), and strictly positive unit Perron vector `v`
satisfies `4 a t ≤ l^2`. -/
theorem weighted_cycle_bound {A : Matrix (Fin 5) (Fin 5) ℝ} {l a t : ℝ}
    {v : Fin 5 → ℝ}
    (hC : IsWeightedFiveCycle A)
    (hSpec : HasRepeatedPairSpectrum A l a (-t))
    (hl : t < l) (hat : a < t) (ha : 0 < a)
    (hv_pos : ∀ i : Fin 5, 0 < v i)
    (hv_unit : ∑ i : Fin 5, v i ^ 2 = 1)
    (hv_eig : A.mulVec v = l • v) :
    4 * a * t ≤ l ^ 2 := by
  obtain ⟨x, _, _, _, _, _, _, hy_cone, hy_sum⟩ :=
    weighted_cycle_identities hC hSpec hl hat ha hv_pos hv_unit hv_eig
  have hnn : 0 ≤ ∑ i : Fin 5, (l / 2 - x i) * (l / 2 - x (i + 1)) :=
    cycle_cone_nonneg hy_cone
  linarith

end SniepRepeatedPair
