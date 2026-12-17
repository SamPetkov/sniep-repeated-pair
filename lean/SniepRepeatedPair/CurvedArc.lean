/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import SniepRepeatedPair.MatrixBasics
import SniepRepeatedPair.SupportReduction
import SniepRepeatedPair.CycleObstruction
import SniepRepeatedPair.HSupport
import SniepRepeatedPair.Sufficiency
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Excluded Region and Its Open Curved Boundary Arc (Section 7)

This file formalizes Section 7 of `paper/main.tex`:
- Remark 7.1 (`rem:region`): exact characterization `excluded_region_iff` of the excluded
  region `𝒰` and verification of its four boundary vertices `excluded_region_vertices`;
- The explicit one-parameter five-cycle family `arcCycleMatrix` (`C_ξ`, eq. (27)) and
  its rational diagonally similar transition matrix `arcRationalMatrix` (`R_ξ`);
- Theorem 7.2 (`thm:arc`):
  * Forward direction (`arcCycleMatrix_realizes`): for every `(a, b)` on the open curved
    arc and `ξ ∈ [0, S/2]`, `C_ξ` is a weighted five-cycle realization of `(1, a, a, b, b)`
    with at least two zero diagonal entries;
  * Involution symmetry (`arcCycleMatrix_involution`): `i ↦ (3 - i) mod 5` carries `C_ξ`
    to `C_{S/2 - ξ}`;
  * Pairwise non-permutation-similarity (`arcCycleMatrix_not_perm_similar`) on `[0, S/4]`;
  * Converse classification (`arc_classification_of_cycle_support` and
    `arc_classification_of_h_support`): every weighted five-cycle or `H`-support realization
    on the open curved arc (with positive unit Perron vector) is permutation similar to
    `C_ξ` for a unique `ξ ∈ [0, S/4]`;
- Remark 7.3 (`rem:arc-LM`): `loewy_mcdonald_perm_eq_arc_midpoint` showing that permuting
  `L(√(1/8 + s/4))` by `(4, 1, 0, 2, 3)` equals `C_{S/4}`.
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem fin5_val_0 : (0 : Fin 5).val = 0 := rfl
private theorem fin5_val_1 : (1 : Fin 5).val = 1 := rfl
private theorem fin5_val_2 : (2 : Fin 5).val = 2 := rfl
private theorem fin5_val_3 : (3 : Fin 5).val = 3 := rfl
private theorem fin5_val_4 : (4 : Fin 5).val = 4 := rfl

private theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
private theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
private theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
private theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
private theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl

private theorem sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ k : Fin 5, f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ :=
  Fin.sum_univ_five f

/-! ### Remark 7.1: Shape and vertices of the excluded region `𝒰` -/

/-- Explicit description of the excluded region `𝒰` (Remark 7.1). -/
def excludedRegion (a b : ℝ) : Prop :=
  (Real.sqrt 5 - 1) / 4 < a ∧ a < 1 ∧
  max (-1 : ℝ) (-(1 + 2 * a) / 2) ≤ b ∧
  b < min (-(1 / (4 * a))) (-(1 + a) / 2)

/-- Remark 7.1 (`rem:region`): for `1 ≥ a ≥ b ≥ -1` and `S ≥ 0`, simultaneous strict
failure of both alternatives in eq. (3) is equivalent to `excludedRegion a b`. -/
theorem excluded_region_iff {a b : ℝ} (hab : b ≤ a) (hb1 : -1 ≤ b) (hS : 0 ≤ traceS a b) :
    (1 + 4 * a * b < 0 ∧ 1 + a + 2 * b < 0) ↔ excludedRegion a b := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_gt1 : 1 < Real.sqrt 5 := by nlinarith
  constructor
  · rintro ⟨hcurve, hline⟩
    obtain ⟨ha_pos, _, _, _, _, ha_lt1⟩ :=
      strict_domain_of_criterion_failure hab hb1 hcurve hline
    have h4a_pos : 0 < 4 * a := by linarith
    have hb_lt_hyp : b < -(1 / (4 * a)) := by
      rw [lt_neg, div_lt_iff₀ h4a_pos]
      have hmul : -b * (4 * a) = -(4 * a * b) := by ring
      linarith
    have hb_lt_line : b < -(1 + a) / 2 := by linarith
    have hb_ge_trace : -(1 + 2 * a) / 2 ≤ b := by
      simp only [traceS] at hS
      linarith
    have hquad_pos : 0 < 4 * a ^ 2 + 2 * a - 1 := by
      have h1 : -(1 + 2 * a) / 2 < -(1 / (4 * a)) := lt_of_le_of_lt hb_ge_trace hb_lt_hyp
      have h2 : 1 / (4 * a) < (1 + 2 * a) / 2 := by linarith
      rw [div_lt_iff₀ h4a_pos] at h2
      have hmul : (1 + 2 * a) / 2 * (4 * a) = 4 * a ^ 2 + 2 * a := by ring
      linarith
    have ha_gt : (Real.sqrt 5 - 1) / 4 < a := by
      have hsq : 5 < (4 * a + 1) ^ 2 := by
        have hid : (4 * a + 1) ^ 2 = 4 * (4 * a ^ 2 + 2 * a - 1) + 5 := by ring
        linarith
      have hpos : 0 < 4 * a + 1 := by linarith
      nlinarith
    exact ⟨ha_gt, ha_lt1, max_le hb1 hb_ge_trace, lt_min hb_lt_hyp hb_lt_line⟩
  · rintro ⟨ha_gt, _, _, hb_lt⟩
    have ha_pos : 0 < a := by linarith
    have h4a_pos : 0 < 4 * a := by linarith
    have hb_lt_hyp : b < -(1 / (4 * a)) := lt_of_lt_of_le hb_lt (min_le_left _ _)
    have hb_lt_line : b < -(1 + a) / 2 := lt_of_lt_of_le hb_lt (min_le_right _ _)
    have hcurve : 1 + 4 * a * b < 0 := by
      have h1 : 1 / (4 * a) < -b := by linarith
      rw [div_lt_iff₀ h4a_pos] at h1
      have hmul : -b * (4 * a) = -(4 * a * b) := by ring
      linarith
    exact ⟨hcurve, by linarith⟩

/-- Verification of the four curvilinear quadrilateral vertices in Remark 7.1:
`(1/2, -1)`, `P1 = ((√5 - 1)/4, -(√5 + 1)/4)`, `P2 = ((√3 - 1)/2, -(√3 + 1)/4)`,
and `(1, -1)`. -/
theorem excluded_region_vertices :
    (traceS (1 / 2) (-1) = 0) ∧
    (let a1 := (Real.sqrt 5 - 1) / 4
     let b1 := -(Real.sqrt 5 + 1) / 4
     traceS a1 b1 = 0 ∧ 1 + 4 * a1 * b1 = 0) ∧
    (let a2 := (Real.sqrt 3 - 1) / 2
     let b2 := -(Real.sqrt 3 + 1) / 4
     1 + 4 * a2 * b2 = 0 ∧ 1 + a2 + 2 * b2 = 0 ∧ 2 * a2 ^ 2 + 2 * a2 - 1 = 0) ∧
    (1 + (1 : ℝ) + 2 * (-1) = 0) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by simp only [traceS]; ring, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, by ring⟩
  · simp only [traceS]; ring
  · ring_nf; rw [h5]; ring
  · ring_nf; rw [h3]; ring
  · ring
  · ring_nf; rw [h3]; ring

/-! ### Open curved boundary arc domain and explicit matrix family `C_ξ`, `R_ξ` -/

/-- Open curved boundary arc of Section 7 (lines 861–864):
`(√5 - 1)/4 < a < (√3 - 1)/2` and `b = -1/(4a)`. -/
def OnOpenCurvedArc (a b : ℝ) : Prop :=
  (Real.sqrt 5 - 1) / 4 < a ∧ a < (Real.sqrt 3 - 1) / 2 ∧ b = -(1 / (4 * a))

/-- Elementary inequalities on the open curved boundary arc (Section 7, lines 865–866). -/
theorem onOpenCurvedArc_props {a b : ℝ} (h : OnOpenCurvedArc a b) :
    let t : ℝ := -b
    let s : ℝ := t - a
    let S : ℝ := 1 - 2 * s
    0 < a ∧ a < 1 / 2 ∧ 1 / 2 < t ∧ t < 1 ∧ a < t ∧
    1 + 4 * a * b = 0 ∧ 4 * a * t = 1 ∧
    0 < s ∧ s < 1 / 2 ∧ 0 < S ∧ S < 1 ∧ S = traceS a b ∧
    1 + a + 2 * b < 0 ∧ S < a := by
  rcases h with ⟨ha_lo, ha_hi, hb_eq⟩
  intro t s S
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h5_gt2 : 2 < Real.sqrt 5 := by nlinarith
  have h3_lt2 : Real.sqrt 3 < 2 := by nlinarith
  have ha_gt_q : 1 / 4 < a := by linarith
  have ha_pos : 0 < a := by linarith
  have ha_lt_half : a < 1 / 2 := by linarith
  have ht_eq : t = 1 / (4 * a) := by simp only [t, hb_eq]; ring
  have h4at : 4 * a * t = 1 := by
    rw [ht_eq]
    field_simp [ha_pos.ne']
  have hcurve : 1 + 4 * a * b = 0 := by
    have hneg : 4 * a * t = -(4 * a * b) := by simp only [t]; ring
    linarith
  have ht_gt_half : 1 / 2 < t := by nlinarith
  have ht_lt_one : t < 1 := by nlinarith
  have hat : a < t := by linarith
  have hs_pos : 0 < s := by simp only [s]; linarith
  have hquad_pos : 0 < 4 * a ^ 2 + 2 * a - 1 := by
    have h1 : Real.sqrt 5 < 4 * a + 1 := by linarith
    have h2 : 5 < (4 * a + 1) ^ 2 := by nlinarith
    have hid : (4 * a + 1) ^ 2 = 4 * (4 * a ^ 2 + 2 * a - 1) + 5 := by ring
    linarith
  have hquad_neg : 2 * a ^ 2 + 2 * a - 1 < 0 := by
    have h1 : 2 * a + 1 < Real.sqrt 3 := by linarith
    have h2 : (2 * a + 1) ^ 2 < 3 := by nlinarith
    have hid : (2 * a + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * a - 1) + 3 := by ring
    linarith
  have hS_eq : S = traceS a b := by simp only [S, s, t, traceS]; ring
  have hS_pos : 0 < S := by
    have hmul : 2 * a * S = 4 * a ^ 2 + 2 * a - 1 := by
      calc 2 * a * S = 4 * a ^ 2 + 2 * a - 4 * a * t := by simp only [S, s]; ring
        _ = 4 * a ^ 2 + 2 * a - 1 := by rw [h4at]
    nlinarith
  have hs_lt_half : s < 1 / 2 := by simp only [S] at hS_pos; linarith
  have hS_lt_one : S < 1 := by simp only [S]; linarith
  have hline : 1 + a + 2 * b < 0 := by
    have hmul : 2 * a * (1 + a + 2 * b) = 2 * a ^ 2 + 2 * a - 1 := by
      have h4ab : 4 * a * b = -1 := by linarith
      calc 2 * a * (1 + a + 2 * b) = 2 * a ^ 2 + 2 * a + 4 * a * b := by ring
        _ = 2 * a ^ 2 + 2 * a - 1 := by rw [h4ab]; ring
    nlinarith
  have hS_lt_a : S < a := by
    rw [hS_eq]
    simp only [traceS]
    linarith
  exact ⟨ha_pos, ha_lt_half, ht_gt_half, ht_lt_one, hat, hcurve, h4at,
    hs_pos, hs_lt_half, hS_pos, hS_lt_one, hS_eq, hline, hS_lt_a⟩

/-- Weight vector `x(ξ) = (1/2 - ξ, 1/2, s + ξ, 1/2, 1/2)` (Section 7, line 868). -/
noncomputable def arcWeights (s xi : ℝ) : Fin 5 → ℝ :=
  fun i =>
    match i.val with
    | 0 => 1 / 2 - xi
    | 2 => s + xi
    | _ => 1 / 2

/-- Rational diagonally similar transition matrix `R_ξ = D⁻¹ C_ξ D`
(README.md and `check_examples.py`). -/
noncomputable def arcRationalMatrix (s xi : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 / 2
    | 0, 4 => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2 - s - xi
    | 1, 2 => s + xi
    | 2, 1 => 1 / 2 - xi
    | 2, 2 => xi
    | 2, 3 => 1 / 2
    | 3, 2 => 1 / 2
    | 3, 4 => 1 / 2
    | 4, 0 => 1 / 2 - xi
    | 4, 3 => s + xi
    | 4, 4 => 1 / 2 - s
    | _, _ => 0

/-- Explicit symmetric weighted five-cycle family `C_ξ` on the open curved arc
(Section 7, eq. (27)). -/
noncomputable def arcCycleMatrix (s xi : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1 / 2
    | 0, 4 => Real.sqrt ((1 / 2 - xi) / 2)
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2 - s - xi
    | 1, 2 => Real.sqrt ((1 / 2 - xi) * (s + xi))
    | 2, 1 => Real.sqrt ((1 / 2 - xi) * (s + xi))
    | 2, 2 => xi
    | 2, 3 => 1 / 2
    | 3, 2 => 1 / 2
    | 3, 4 => Real.sqrt ((s + xi) / 2)
    | 4, 0 => Real.sqrt ((1 / 2 - xi) / 2)
    | 4, 3 => Real.sqrt ((s + xi) / 2)
    | 4, 4 => 1 / 2 - s
    | _, _ => 0

private noncomputable def arcP5 (s xi : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => -1 / 2
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => s + xi
    | 1, 4 => s + xi
    | 2, 0 => 1
    | 2, 2 => xi - 1 / 2
    | 2, 3 => 1
    | 2, 4 => xi - 1 / 2
    | 3, 0 => 1
    | 3, 3 => -1
    | 3, 4 => 1 / 2
    | 4, 0 => 1
    | 4, 2 => 1 / 2 - xi
    | 4, 4 => -s - xi
    | _, _ => 0

private noncomputable def arcQ5 (s xi : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let D1 : ℝ := 4 * s + 3
  let D2 : ℝ := s * (4 * s + 3)
  let D3 : ℝ := 2 * s * (4 * s + 3)
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -(2 * xi - 1) / D1
    | 0, 1 => -(2 * xi - 1) / D1
    | 0, 2 => 2 * (s + xi) / D1
    | 0, 3 => 2 * (s + xi) / D1
    | 0, 4 => 1 / D1
    | 1, 0 => (4 * s ^ 2 + 2 * s * xi + 4 * s + 3 * xi) / D2
    | 1, 1 => (2 * s * xi + s + 3 * xi) / D2
    | 1, 2 => -(s + xi) * (2 * s + 3) / D2
    | 1, 3 => -(s + xi) * (2 * s + 3) / D2
    | 1, 4 => 1 / D1
    | 2, 0 => 2 * (2 * s + 3 * xi) / D2
    | 2, 1 => 2 * (2 * s + 3 * xi) / D2
    | 2, 2 => -6 * (s + xi) / D2
    | 2, 3 => -6 * (s + xi) / D2
    | 2, 4 => 4 / D1
    | 3, 0 => -(2 * s + 3) * (2 * xi - 1) / D3
    | 3, 1 => -(2 * s + 3) * (2 * xi - 1) / D3
    | 3, 2 => (4 * s ^ 2 + 4 * s * xi + 2 * s + 6 * xi - 3) / D3
    | 3, 3 => -(4 * s ^ 2 - 4 * s * xi + 4 * s - 6 * xi + 3) / D3
    | 3, 4 => -1 / D1
    | 4, 0 => -3 * (2 * xi - 1) / D2
    | 4, 1 => -3 * (2 * xi - 1) / D2
    | 4, 2 => (2 * s + 6 * xi - 3) / D2
    | 4, 3 => (2 * s + 6 * xi - 3) / D2
    | _, _ => -4 / D1

private theorem arc_hQP {s : ℝ} (hs : 0 < s) (xi : ℝ) : arcQ5 s xi * arcP5 s xi = 1 := by
  have hs_ne : s ≠ 0 := hs.ne'
  have h4s3_ne : 4 * s + 3 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    dsimp only [arcQ5, arcP5, Matrix.of_apply] <;>
    simp only [Matrix.one_apply, ite_true] <;>
    (try rw [if_neg (by decide)]) <;>
    (try field_simp [hs_ne, h4s3_ne]) <;>
    ring

private theorem arc_hAP_0 (s xi : ℝ) (j : Fin 5) :
    (arcRationalMatrix s xi * arcP5 s xi) ⟨0, by decide⟩ j =
      (arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s)) ⟨0, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [arcRationalMatrix, arcP5, block122, Matrix.of_apply] <;>
    ring

private theorem arc_hAP_1 (s xi : ℝ) (j : Fin 5) :
    (arcRationalMatrix s xi * arcP5 s xi) ⟨1, by decide⟩ j =
      (arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s)) ⟨1, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [arcRationalMatrix, arcP5, block122, Matrix.of_apply] <;>
    ring

private theorem arc_hAP_2 (s xi : ℝ) (j : Fin 5) :
    (arcRationalMatrix s xi * arcP5 s xi) ⟨2, by decide⟩ j =
      (arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s)) ⟨2, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [arcRationalMatrix, arcP5, block122, Matrix.of_apply] <;>
    ring

private theorem arc_hAP_3 (s xi : ℝ) (j : Fin 5) :
    (arcRationalMatrix s xi * arcP5 s xi) ⟨3, by decide⟩ j =
      (arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s)) ⟨3, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [arcRationalMatrix, arcP5, block122, Matrix.of_apply] <;>
    ring

private theorem arc_hAP_4 (s xi : ℝ) (j : Fin 5) :
    (arcRationalMatrix s xi * arcP5 s xi) ⟨4, by decide⟩ j =
      (arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s)) ⟨4, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [arcRationalMatrix, arcP5, block122, Matrix.of_apply] <;>
    ring

private theorem arc_hAP (s xi : ℝ) :
    arcRationalMatrix s xi * arcP5 s xi =
      arcP5 s xi * block122 1 0 (1 / 4) 1 (-s) 0 (1 / 4) 1 (-s) := by
  ext i j
  fin_cases i
  · exact arc_hAP_0 s xi j
  · exact arc_hAP_1 s xi j
  · exact arc_hAP_2 s xi j
  · exact arc_hAP_3 s xi j
  · exact arc_hAP_4 s xi j

/-- Exact characteristic polynomial of the rational matrix `arcRationalMatrix s xi` for
any `s > 0` and any real `ξ`: `(X - 1) (X^2 + s X - 1/4)^2`. -/
theorem arcRationalMatrix_charpoly {s : ℝ} (hs : 0 < s) (xi : ℝ) :
    (arcRationalMatrix s xi).charpoly =
      (Polynomial.X - Polynomial.C 1) *
      (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 := by
  rw [charpoly_eq_of_conj (arc_hQP hs xi) (arc_hAP s xi), charpoly_block122]
  have hq :
      (Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C (-s)) -
        Polynomial.C ((1 / 4 : ℝ) * 1) =
      Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C (1 / 4 : ℝ) := by
    rw [map_zero, Polynomial.C_neg, mul_one]
    ring
  rw [hq]
  ring

/-- Diagonal similarity `C_ξ * D = D * R_ξ` between `arcCycleMatrix` and
`arcRationalMatrix`, with `D_ii = √(x_{i-1} x_i) > 0`. -/
theorem arcCycleMatrix_charpoly_eq_rational {s xi : ℝ}
    (h1 : 0 < 1 / 2 - xi) (h2 : 0 < s + xi) :
    (arcCycleMatrix s xi).charpoly = (arcRationalMatrix s xi).charpoly := by
  let d : Fin 5 → ℝ := fun i =>
    match i.val with
    | 0 => Real.sqrt ((1 / 2 - xi) / 2)
    | 1 => Real.sqrt ((1 / 2 - xi) / 2)
    | 2 => Real.sqrt ((s + xi) / 2)
    | 3 => Real.sqrt ((s + xi) / 2)
    | _ => 1 / 2
  have hd_ne : ∀ i : Fin 5, d i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [d]
    · exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · norm_num
  apply charpoly_diag_sim d hd_ne
  have hsq1 : Real.sqrt ((1 / 2 - xi) / 2) * Real.sqrt ((1 / 2 - xi) / 2) = (1 / 2 - xi) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt ((s + xi) / 2) * Real.sqrt ((s + xi) / 2) = (s + xi) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have h12 : Real.sqrt ((1 / 2 - xi) * (s + xi)) * Real.sqrt ((s + xi) / 2) =
      Real.sqrt ((1 / 2 - xi) / 2) * (s + xi) := by
    calc Real.sqrt ((1 / 2 - xi) * (s + xi)) * Real.sqrt ((s + xi) / 2)
        = Real.sqrt (((1 / 2 - xi) * (s + xi)) * ((s + xi) / 2)) :=
          (Real.sqrt_mul (mul_nonneg h1.le h2.le) _).symm
      _ = Real.sqrt (((1 / 2 - xi) / 2) * (s + xi) ^ 2) := by congr 1; ring
      _ = Real.sqrt ((1 / 2 - xi) / 2) * Real.sqrt ((s + xi) ^ 2) :=
          Real.sqrt_mul (by linarith) _
      _ = Real.sqrt ((1 / 2 - xi) / 2) * (s + xi) := by rw [Real.sqrt_sq h2.le]
  have h21 : Real.sqrt ((1 / 2 - xi) * (s + xi)) * Real.sqrt ((1 / 2 - xi) / 2) =
      Real.sqrt ((s + xi) / 2) * (1 / 2 - xi) := by
    calc Real.sqrt ((1 / 2 - xi) * (s + xi)) * Real.sqrt ((1 / 2 - xi) / 2)
        = Real.sqrt (((1 / 2 - xi) * (s + xi)) * ((1 / 2 - xi) / 2)) :=
          (Real.sqrt_mul (mul_nonneg h1.le h2.le) _).symm
      _ = Real.sqrt (((s + xi) / 2) * (1 / 2 - xi) ^ 2) := by congr 1; ring
      _ = Real.sqrt ((s + xi) / 2) * Real.sqrt ((1 / 2 - xi) ^ 2) :=
          Real.sqrt_mul (by linarith) _
      _ = Real.sqrt ((s + xi) / 2) * (1 / 2 - xi) := by rw [Real.sqrt_sq h1.le]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [arcCycleMatrix, arcRationalMatrix, d, Matrix.of_apply] <;>
    first
      | exact h12
      | exact h21
      | (rw [hsq1]; ring)
      | (rw [hsq2]; ring)
      | ring

/-! ### Theorem 7.2: Forward realization, involution, distinctness, and classification -/

/-- Theorem 7.2 (`thm:arc`), forward direction:
for `(a, b)` on the open curved arc, `s = -a - b`, `S = 1 - 2s`, and every `ξ ∈ [0, S/2]`,
`arcCycleMatrix s xi` is a symmetric nonnegative weighted five-cycle with spectrum
`(1, a, a, b, b)` and at least two vanishing diagonal entries (`0` and `3`). -/
theorem arcCycleMatrix_realizes {a b xi : ℝ} (harc : OnOpenCurvedArc a b)
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ (1 - 2 * (-a - b)) / 2) :
    let s : ℝ := -a - b
    IsWeightedFiveCycle (arcCycleMatrix s xi) ∧
    HasRepeatedPairSpectrum (arcCycleMatrix s xi) 1 a b ∧
    arcCycleMatrix s xi 0 0 = 0 ∧ arcCycleMatrix s xi 3 3 = 0 := by
  intro s
  obtain ⟨_, _, _, _, _, hcurve, _, hs_pos, hs_lt_half, _, _, _, _, _⟩ :=
    onOpenCurvedArc_props harc
  have hs_eq : s = -b - a := by simp only [s]; ring
  have hs_pos' : 0 < s := by rw [hs_eq]; exact hs_pos
  have h1 : 0 < 1 / 2 - xi := by linarith
  have h2 : 0 < s + xi := by linarith
  have hdiag1 : 0 ≤ 1 / 2 - s - xi := by linarith
  have hdiag4 : 0 ≤ 1 / 2 - s := by linarith
  have hSN : IsSymmNonneg (arcCycleMatrix s xi) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm.ext_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [arcCycleMatrix, Matrix.of_apply] <;>
        first | exact le_rfl | linarith | exact Real.sqrt_nonneg _
  have hWC : IsWeightedFiveCycle (arcCycleMatrix s xi) := by
    refine ⟨hSN, ?_⟩
    intro i
    fin_cases i
    · exact ⟨by change (0 : ℝ) < 1 / 2; norm_num, rfl⟩
    · exact ⟨by change (0 : ℝ) < Real.sqrt ((1 / 2 - xi) * (s + xi)); exact Real.sqrt_pos.mpr (mul_pos h1 h2), rfl⟩
    · exact ⟨by change (0 : ℝ) < 1 / 2; norm_num, rfl⟩
    · exact ⟨by change (0 : ℝ) < Real.sqrt ((s + xi) / 2); exact Real.sqrt_pos.mpr (by linarith), rfl⟩
    · exact ⟨by change (0 : ℝ) < Real.sqrt ((1 / 2 - xi) / 2); exact Real.sqrt_pos.mpr (by linarith), rfl⟩
  have hSpec : HasRepeatedPairSpectrum (arcCycleMatrix s xi) 1 a b := by
    unfold HasRepeatedPairSpectrum
    rw [arcCycleMatrix_charpoly_eq_rational h1 h2, arcRationalMatrix_charpoly hs_pos' xi]
    have hquad :
        Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C (1 / 4 : ℝ) =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
      have hs_ab : Polynomial.C s = -(Polynomial.C a + Polynomial.C b) := by
        rw [← Polynomial.C_add, ← Polynomial.C_neg]; congr 1; simp only [s]; ring
      have hab : Polynomial.C (1 / 4 : ℝ) = -(Polynomial.C a * Polynomial.C b) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_neg]; congr 1; linarith
      rw [hs_ab, hab]
      ring
    rw [hquad]
    ring
  exact ⟨hWC, hSpec, rfl, rfl⟩

/-- Reversal involution `i ↦ (3 - i) mod 5` (`0 ↔ 3`, `1 ↔ 2`, `4 ↔ 4`) carrying `C_ξ`
to `C_{S/2 - ξ}` (Theorem 7.2, lines 975–979). -/
def arcInvolutionPerm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
    | _ => 4
  invFun i :=
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Theorem 7.2 (`thm:arc`), parameter reflection:
`arcInvolutionPerm` conjugates `C_ξ` to `C_{S/2 - ξ}` where `S = 1 - 2 s`. -/
theorem arcCycleMatrix_involution (s xi : ℝ) :
    (arcCycleMatrix s xi).submatrix arcInvolutionPerm arcInvolutionPerm =
      arcCycleMatrix s ((1 - 2 * s) / 2 - xi) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, arcInvolutionPerm, Equiv.coe_fn_mk,
      arcCycleMatrix, Matrix.of_apply,
      fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;>
    first
      | rfl
      | (apply congrArg Real.sqrt; ring)
      | ring

/-- Theorem 7.2 (`thm:arc`), pairwise non-permutation-similarity:
the matrices `C_ξ` for `0 ≤ ξ ≤ S/4` (with `S = 1 - 2s`) are pairwise not permutation
similar, distinguished by the sum of squares of their diagonal entries. -/
theorem arcCycleMatrix_not_perm_similar {s xi1 xi2 : ℝ}
    (h1_hi : xi1 ≤ (1 - 2 * s) / 4) (h2_hi : xi2 ≤ (1 - 2 * s) / 4)
    (hsim : IsPermSimilar (arcCycleMatrix s xi1) (arcCycleMatrix s xi2)) :
    xi1 = xi2 := by
  have hsq := hsim.diag_sq_sum_eq
  simp only [Fin.sum_univ_five, arcCycleMatrix, Matrix.of_apply,
    fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] at hsq
  have hfact :
      2 * (xi2 - xi1) * (xi2 + xi1 - (1 - 2 * s) / 2) = 0 := by
    linarith [show
      ((1 / 2 - s - xi2) ^ 2 + xi2 ^ 2) - ((1 / 2 - s - xi1) ^ 2 + xi1 ^ 2) =
        2 * (xi2 - xi1) * (xi2 + xi1 - (1 - 2 * s) / 2) by ring]
  rcases mul_eq_zero.mp hfact with hleft | hright
  · linarith
  · linarith

/-- Cyclic shift permutation `i ↦ i + k` on `Fin 5`. -/
def cyclicShiftPerm (k : Fin 5) : Equiv.Perm (Fin 5) where
  toFun i := i + k
  invFun i := i - k
  left_inv i := by fin_cases k <;> fin_cases i <;> rfl
  right_inv i := by fin_cases k <;> fin_cases i <;> rfl

/-- Theorem 7.2 (`thm:arc`), converse classification for weighted five-cycles:
every weighted five-cycle realization `A` of `(1, a, a, b, b)` on the open curved arc
with positive unit Perron vector `v` is permutation similar to `arcCycleMatrix (-a - b) ξ`
for a unique `ξ ∈ [0, S/4]`. -/
theorem arc_classification_of_cycle_support {A : Matrix (Fin 5) (Fin 5) ℝ} {a b : ℝ}
    {v : Fin 5 → ℝ}
    (harc : OnOpenCurvedArc a b)
    (hC : IsWeightedFiveCycle A)
    (hSpec : HasRepeatedPairSpectrum A 1 a b)
    (hv_pos : ∀ i : Fin 5, 0 < v i)
    (hv_unit : ∑ i : Fin 5, v i ^ 2 = 1)
    (hv_eig : A.mulVec v = (1 : ℝ) • v) :
    let s : ℝ := -a - b
    let S : ℝ := 1 - 2 * s
    ∃! xi : ℝ, 0 ≤ xi ∧ xi ≤ S / 4 ∧ IsPermSimilar A (arcCycleMatrix s xi) := by
  intro s S
  obtain ⟨ha_pos, _, _, ht_lt1, hat, _, h4at, hs_pos, _, _, _, _, _, _⟩ :=
    onOpenCurvedArc_props harc
  have hSpec' : HasRepeatedPairSpectrum A 1 a (-(-b)) := by simpa only [neg_neg] using hSpec
  obtain ⟨x, _, hdiag, hedge, _, hsum_x, _, hy_cone, hy_sum⟩ :=
    weighted_cycle_identities hC hSpec' ht_lt1 hat ha_pos hv_pos hv_unit hv_eig
  let y : Fin 5 → ℝ := fun i => 1 / 2 - x i
  have hy_sum0 : ∑ i : Fin 5, y i * y (i + 1) = 0 := by
    have h1 : (1 : ℝ) ^ 2 / 4 - a * (-b) = 0 := by
      have hassoc : 4 * (a * (-b)) = 4 * a * (-b) := by ring
      linarith [h4at, hassoc]
    simpa only [y] using hy_sum.trans h1
  obtain ⟨hy_nn, k, hk1, hk3, hk4⟩ := cycle_cone_eq_zero_classification hy_cone hy_sum0
  -- Sum of y_i equals S/2.
  have hsum_y : ∑ i : Fin 5, y i = S / 2 := by
    rw [Fin.sum_univ_five] at hsum_x ⊢
    simp only [y, S, s]
    linarith
  have hsum_y_shift : y k + y (k + 1) + y (k + 2) + y (k + 3) + y (k + 4) = S / 2 := by
    rw [Fin.sum_univ_five] at hsum_y
    fin_cases k
    · change y 0 + y 1 + y 2 + y 3 + y 4 = S / 2; linarith
    · change y 1 + y 2 + y 3 + y 4 + y 0 = S / 2; linarith
    · change y 2 + y 3 + y 4 + y 0 + y 1 = S / 2; linarith
    · change y 3 + y 4 + y 0 + y 1 + y 2 = S / 2; linarith
    · change y 4 + y 0 + y 1 + y 2 + y 3 = S / 2; linarith
  let xi0 : ℝ := y k
  have hxi0_nn : 0 ≤ xi0 := hy_nn k
  have hyk2_eq : y (k + 2) = S / 2 - xi0 := by
    have hsh := hsum_y_shift
    simp only [y] at hsh
    simp only [xi0, y]
    linarith [hsh, hk1, hk3, hk4]
  have hxi0_le : xi0 ≤ S / 2 := by
    have h2 : 0 ≤ y (k + 2) := hy_nn (k + 2)
    linarith
  -- Compute x (i + k) for each i : Fin 5.
  have hx0 : x (0 + k) = 1 / 2 - xi0 := by
    have : 0 + k = k := by fin_cases k <;> rfl
    rw [this]; simp only [xi0, y]; ring
  have hx1 : x (1 + k) = 1 / 2 := by
    have : 1 + k = k + 1 := by fin_cases k <;> rfl
    rw [this]; linarith
  have hx2 : x (2 + k) = s + xi0 := by
    have : 2 + k = k + 2 := by fin_cases k <;> rfl
    rw [this]; simp only [y] at hyk2_eq; simp only [S] at hyk2_eq; linarith
  have hx3 : x (3 + k) = 1 / 2 := by
    have : 3 + k = k + 3 := by fin_cases k <;> rfl
    rw [this]; linarith
  have hx4 : x (4 + k) = 1 / 2 := by
    have : 4 + k = k + 4 := by fin_cases k <;> rfl
    rw [this]; linarith
  -- Show A.submatrix (cyclicShiftPerm k) (cyclicShiftPerm k) = arcCycleMatrix s xi0.
  have hsim0 : A.submatrix (cyclicShiftPerm k) (cyclicShiftPerm k) = arcCycleMatrix s xi0 := by
    have hsym := Matrix.IsSymm.ext_iff.mp hC.1.1
    have hzero2 : ∀ i : Fin 5, A i (i + 2) = 0 := fun i => (hC.2 i).2
    have hzero3 : ∀ i : Fin 5, A i (i + 3) = 0 := by
      intro i
      have hstep : (i + 3) + 2 = i := by fin_cases i <;> rfl
      calc A i (i + 3) = A (i + 3) i := hsym (i + 3) i
        _ = A (i + 3) ((i + 3) + 2) := by rw [hstep]
        _ = 0 := hzero2 (i + 3)
    have hadd_assoc : ∀ a b : Fin 5, (a + k) + b = (a + b) + k := by
      intro p q; fin_cases p <;> fin_cases q <;> fin_cases k <;> rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, cyclicShiftPerm, Equiv.coe_fn_mk,
        fin5_mk_0, fin5_mk_1, fin5_mk_2, fin5_mk_3, fin5_mk_4]
    · -- (0, 0)
      rw [hdiag (0 + k), hadd_assoc, hadd_assoc]
      change 1 - x (1 + k) - x (3 + k) = 0
      rw [hx1, hx3]; ring
    · -- (0, 1)
      have h01 : (0 + k) + 1 = 1 + k := hadd_assoc 0 1
      rw [← h01, hedge (0 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (4 + k) * x (1 + k)) = 1 / 2
      rw [hx4, hx1, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    · -- (0, 2)
      have h02 : (0 + k) + 2 = 2 + k := hadd_assoc 0 2
      rw [← h02, hzero2 (0 + k)]; rfl
    · -- (0, 3)
      have h03 : (0 + k) + 3 = 3 + k := hadd_assoc 0 3
      rw [← h03, hzero3 (0 + k)]; rfl
    · -- (0, 4)
      have h40 : (4 + k) + 1 = 0 + k := hadd_assoc 4 1
      rw [hsym (4 + k) (0 + k), ← h40, hedge (4 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (3 + k) * x (0 + k)) = Real.sqrt ((1 / 2 - xi0) / 2)
      rw [hx3, hx0]; congr 1; ring
    · -- (1, 0)
      have h01 : (0 + k) + 1 = 1 + k := hadd_assoc 0 1
      rw [hsym (0 + k) (1 + k), ← h01, hedge (0 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (4 + k) * x (1 + k)) = 1 / 2
      rw [hx4, hx1, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    · -- (1, 1)
      rw [hdiag (1 + k), hadd_assoc, hadd_assoc]
      change 1 - x (2 + k) - x (4 + k) = 1 / 2 - s - xi0
      rw [hx2, hx4]; ring
    · -- (1, 2)
      have h12 : (1 + k) + 1 = 2 + k := hadd_assoc 1 1
      rw [← h12, hedge (1 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (0 + k) * x (2 + k)) = arcCycleMatrix s xi0 1 2
      rw [hx0, hx2]; rfl
    · -- (1, 3)
      have h13 : (1 + k) + 2 = 3 + k := hadd_assoc 1 2
      rw [← h13, hzero2 (1 + k)]; rfl
    · -- (1, 4)
      have h14 : (1 + k) + 3 = 4 + k := hadd_assoc 1 3
      rw [← h14, hzero3 (1 + k)]; rfl
    · -- (2, 0)
      have h20 : (2 + k) + 3 = 0 + k := hadd_assoc 2 3
      rw [← h20, hzero3 (2 + k)]; rfl
    · -- (2, 1)
      have h12 : (1 + k) + 1 = 2 + k := hadd_assoc 1 1
      rw [hsym (1 + k) (2 + k), ← h12, hedge (1 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (0 + k) * x (2 + k)) = arcCycleMatrix s xi0 2 1
      rw [hx0, hx2]; rfl
    · -- (2, 2)
      rw [hdiag (2 + k), hadd_assoc, hadd_assoc]
      change 1 - x (3 + k) - x (0 + k) = xi0
      rw [hx3, hx0]; ring
    · -- (2, 3)
      have h23 : (2 + k) + 1 = 3 + k := hadd_assoc 2 1
      rw [← h23, hedge (2 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (1 + k) * x (3 + k)) = 1 / 2
      rw [hx1, hx3, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    · -- (2, 4)
      have h24 : (2 + k) + 2 = 4 + k := hadd_assoc 2 2
      rw [← h24, hzero2 (2 + k)]; rfl
    · -- (3, 0)
      have h30 : (3 + k) + 2 = 0 + k := hadd_assoc 3 2
      rw [← h30, hzero2 (3 + k)]; rfl
    · -- (3, 1)
      have h31 : (3 + k) + 3 = 1 + k := hadd_assoc 3 3
      rw [← h31, hzero3 (3 + k)]; rfl
    · -- (3, 2)
      have h23 : (2 + k) + 1 = 3 + k := hadd_assoc 2 1
      rw [hsym (2 + k) (3 + k), ← h23, hedge (2 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (1 + k) * x (3 + k)) = 1 / 2
      rw [hx1, hx3, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    · -- (3, 3)
      rw [hdiag (3 + k), hadd_assoc, hadd_assoc]
      change 1 - x (4 + k) - x (1 + k) = 0
      rw [hx4, hx1]; ring
    · -- (3, 4)
      have h34 : (3 + k) + 1 = 4 + k := hadd_assoc 3 1
      rw [← h34, hedge (3 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (2 + k) * x (4 + k)) = Real.sqrt ((s + xi0) / 2)
      rw [hx2, hx4]; congr 1; ring
    · -- (4, 0)
      have h40 : (4 + k) + 1 = 0 + k := hadd_assoc 4 1
      rw [← h40, hedge (4 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (3 + k) * x (0 + k)) = Real.sqrt ((1 / 2 - xi0) / 2)
      rw [hx3, hx0]; congr 1; ring
    · -- (4, 1)
      have h41 : (4 + k) + 2 = 1 + k := hadd_assoc 4 2
      rw [← h41, hzero2 (4 + k)]; rfl
    · -- (4, 2)
      have h42 : (4 + k) + 3 = 2 + k := hadd_assoc 4 3
      rw [← h42, hzero3 (4 + k)]; rfl
    · -- (4, 3)
      have h34 : (3 + k) + 1 = 4 + k := hadd_assoc 3 1
      rw [hsym (3 + k) (4 + k), ← h34, hedge (3 + k), hadd_assoc, hadd_assoc]
      change Real.sqrt (x (2 + k) * x (4 + k)) = Real.sqrt ((s + xi0) / 2)
      rw [hx2, hx4]; congr 1; ring
    · -- (4, 4)
      rw [hdiag (4 + k), hadd_assoc, hadd_assoc]
      change 1 - x (0 + k) - x (2 + k) = 1 / 2 - s
      rw [hx0, hx2]; ring
  have hperm0 : IsPermSimilar A (arcCycleMatrix s xi0) := ⟨cyclicShiftPerm k, hsim0.symm⟩
  -- Reduce xi0 ∈ [0, S/2] to [0, S/4] via arcInvolutionPerm, then prove uniqueness.
  by_cases hhalf : xi0 ≤ S / 4
  · refine ⟨xi0, ⟨hxi0_nn, hhalf, hperm0⟩, ?_⟩
    rintro xi' ⟨_, hxi'_le, hsim'⟩
    exact (arcCycleMatrix_not_perm_similar hhalf hxi'_le (hperm0.symm.trans hsim')).symm
  · have hxi_ref_nn : 0 ≤ S / 2 - xi0 := by linarith
    have hxi_ref_le : S / 2 - xi0 ≤ S / 4 := by linarith
    have hperm_ref : IsPermSimilar A (arcCycleMatrix s (S / 2 - xi0)) :=
      hperm0.trans ⟨arcInvolutionPerm, (arcCycleMatrix_involution s xi0).symm⟩
    refine ⟨S / 2 - xi0, ⟨hxi_ref_nn, hxi_ref_le, hperm_ref⟩, ?_⟩
    rintro xi' ⟨_, hxi'_le, hsim'⟩
    exact (arcCycleMatrix_not_perm_similar hxi_ref_le hxi'_le (hperm_ref.symm.trans hsim')).symm

/-- Theorem 7.2 (`thm:arc`), converse classification for `H`-support realizations:
any `H`-support realization on the open curved arc with positive unit Perron vector
has `z = 0` and is permutation similar to `arcCycleMatrix (-a - b) ξ` for a unique
`ξ ∈ [0, S/4]`. -/
theorem arc_classification_of_h_support {d e f z x0 x1 x2 x3 x4 a b : ℝ} {u : Fin 5 → ℝ}
    (harc : OnOpenCurvedArc a b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hSpec : HasRepeatedPairSpectrum (hSupportMatrix d e f z x0 x1 x2 x3 x4) 1 a b)
    (hu_pos : ∀ i : Fin 5, 0 < u i)
    (hu_unit : ∑ i : Fin 5, u i ^ 2 = 1)
    (hu_eig : (hSupportMatrix d e f z x0 x1 x2 x3 x4).mulVec u = (1 : ℝ) • u) :
    let s : ℝ := -a - b
    let S : ℝ := 1 - 2 * s
    z = 0 ∧
    ∃! xi : ℝ, 0 ≤ xi ∧ xi ≤ S / 4 ∧
      IsPermSimilar (hSupportMatrix d e f z x0 x1 x2 x3 x4) (arcCycleMatrix s xi) := by
  intro s S
  obtain ⟨ha_pos, _, _, ht_lt1, hat, hcurve, _, _, _, _, _, _, hline, _⟩ :=
    onOpenCurvedArc_props harc
  have hab_q : -(a * b) = 1 / 4 := by linarith
  have hz0 : z = 0 :=
    h_support_chord_zero_on_arc hd he hf hz hx0 hx1 hx2 hx3 hx4
      ha_pos hat ht_lt1 hab_q hline hSpec hu_pos hu_unit hu_eig
  refine ⟨hz0, ?_⟩
  subst hz0
  have hWC : IsWeightedFiveCycle (hSupportMatrix d e f 0 x0 x1 x2 x3 x4) :=
    hSupportMatrix_isWeightedFiveCycle_of_z_eq_zero hd he hf hx0 hx1 hx2 hx3 hx4
  exact arc_classification_of_cycle_support harc hWC hSpec hu_pos hu_unit hu_eig

/-! ### Remark 7.3: Loewy–McDonald matrix as the symmetric midpoint `C_{S/4}` -/

/-- Vertex permutation `(4, 1, 0, 2, 3)` (0-based for `5, 2, 1, 3, 4` in Remark 7.3)
carrying `L(√(1/8 + s/4))` to `C_{S/4}`. -/
def arcLMPerm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | _ => 3
  invFun i :=
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | _ => 0
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Remark 7.3 (`rem:arc-LM`): for `0 < s < 1/2` and `x = √(1/8 + s/4)`, permuting the
Loewy–McDonald matrix `L(x)` by `arcLMPerm` gives identically `C_{S/4}` where `S = 1 - 2s`. -/
theorem loewy_mcdonald_perm_eq_arc_midpoint {s : ℝ} (hs0 : 0 < s) :
    let x : ℝ := Real.sqrt (1 / 8 + s / 4)
    (loewyMcDonaldMatrix x).submatrix arcLMPerm arcLMPerm =
      arcCycleMatrix s ((1 - 2 * s) / 4) := by
  intro x
  have hrad_pos : 0 < 1 / 8 + s / 4 := by linarith
  have hx_sq : x ^ 2 = 1 / 8 + s / 4 := Real.sq_sqrt hrad_pos.le
  have hmid : 2 * x ^ 2 = Real.sqrt ((1 / 2 - (1 - 2 * s) / 4) * (s + (1 - 2 * s) / 4)) := by
    have h1 : (1 / 2 - (1 - 2 * s) / 4) * (s + (1 - 2 * s) / 4) = ((1 + 2 * s) / 4) ^ 2 := by
      ring
    rw [h1, Real.sqrt_sq (by linarith), hx_sq]
    ring
  have hhalf_eq : x = Real.sqrt ((1 / 2 - (1 - 2 * s) / 4) / 2) := by
    simp only [x]; congr 1; ring
  have hhalf_eq2 : x = Real.sqrt ((s + (1 - 2 * s) / 4) / 2) := by
    simp only [x]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, arcLMPerm, Equiv.coe_fn_mk,
      loewyMcDonaldMatrix, arcCycleMatrix, Matrix.of_apply,
      fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;>
    first
      | rfl
      | exact hmid
      | exact hhalf_eq
      | exact hhalf_eq2
      | (rw [hx_sq]; ring)

end SniepRepeatedPair
