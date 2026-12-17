/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import SniepRepeatedPair.MatrixBasics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Reconstruction of Known Sufficiency (Section 6)

This file completely formalizes Proposition 6.1 (`prop:sufficiency`) of `paper/main.tex`
with explicit `5 × 5` symmetric nonnegative realizations and exact characteristic
polynomial proofs on every branch:
1. Nonnegative branch (`b ≥ 0`): diagonal matrix;
2. One-positive-eigenvalue branch (`a ≤ 0`): block matrix `onePosMatrix` with `3 + 2`
   rational similarity;
3. Linear branch (`a > 0 > b`, `1 + a + 2b ≥ 0`): direct sum `B ⊕ [a]` with rational
   diagonalization;
4. Curved circulant branch (`a > 0 > b`, `1 + a + 2b < 0`, `1 + 4ab ≥ 0`, `s ≥ √(at)`):
   symmetric circulant plus rank-one update `(1 - ρ)/5 · J_5` with explicit `ℚ(√5)`
   diagonalization;
5. Curved Loewy–McDonald branch (`s ≤ √(at)`): `ρ L(x) + (1 - ρ) u uᵀ` with explicit
   `1 + 2 + 2` block similarity (free of nested square roots), plus the exact joining
   endpoint identity at `x = 1/2` (`loewy_mcdonald_join_endpoint`).
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem fin5_val_0 : (0 : Fin 5).val = 0 := rfl
private theorem fin5_val_1 : (1 : Fin 5).val = 1 := rfl
private theorem fin5_val_2 : (2 : Fin 5).val = 2 := rfl
private theorem fin5_val_3 : (3 : Fin 5).val = 3 := rfl
private theorem fin5_val_4 : (4 : Fin 5).val = 4 := rfl

private theorem sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ k : Fin 5, f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ :=
  Fin.sum_univ_five f

/-! ### Branch 1: Nonnegative spectrum (`b ≥ 0`) -/

/-- Diagonal matrix realizing `(1, a, a, b, b)` when `b ≥ 0`. -/
noncomputable def diagRealization (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i =>
    match i.val with
    | 0 => 1
    | 1 => a
    | 2 => a
    | 3 => b
    | _ => b

theorem realize_nonneg_branch {a b : ℝ} (hab : b ≤ a) (hb0 : 0 ≤ b) :
    IsSymmNonneg (diagRealization a b) ∧ HasRepeatedPairSpectrum (diagRealization a b) 1 a b := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diagRealization]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [diagRealization, Matrix.diagonal_apply, ite_true] <;>
      first
        | linarith
        | rw [if_neg (by decide)]
  · unfold HasRepeatedPairSpectrum
    rw [diagRealization, charpoly_diagonal_fin5]
    simp only [fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4]
    ring

/-! ### Branch 2: One-positive-eigenvalue case (`a ≤ 0`) -/

/-- Explicit `5 × 5` matrix `C` for the one-positive-eigenvalue branch (Section 6,
lines 698–708), parameterized by `a, b` and cross entry `c`. -/
noncomputable def onePosMatrix (a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => -a
    | 0, 2 => -a
    | 0, 3 => c
    | 0, 4 => c
    | 1, 0 => -a
    | 1, 2 => -a
    | 1, 3 => c
    | 1, 4 => c
    | 2, 0 => -a
    | 2, 1 => -a
    | 2, 3 => c
    | 2, 4 => c
    | 3, 0 => c
    | 3, 1 => c
    | 3, 2 => c
    | 3, 3 => traceS a b / 2
    | 3, 4 => (1 + 2 * a) / 2
    | 4, 0 => c
    | 4, 1 => c
    | 4, 2 => c
    | 4, 3 => (1 + 2 * a) / 2
    | 4, 4 => traceS a b / 2
    | _, _ => 0

private noncomputable def onePosP : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 3 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 1 => -2
    | 2, 3 => 1
    | 3, 2 => 1
    | 3, 4 => 1
    | 4, 2 => -1
    | 4, 4 => 1
    | _, _ => 0

private noncomputable def onePosQ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => -1 / 2
    | 1, 0 => 1 / 6
    | 1, 1 => 1 / 6
    | 1, 2 => -1 / 3
    | 2, 3 => 1 / 2
    | 2, 4 => -1 / 2
    | 3, 0 => 1 / 3
    | 3, 1 => 1 / 3
    | 3, 2 => 1 / 3
    | 4, 3 => 1 / 2
    | 4, 4 => 1 / 2
    | _, _ => 0

private theorem onePos_hQP : onePosQ * onePosP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    dsimp only [onePosQ, onePosP, Matrix.of_apply] <;>
    simp only [Matrix.one_apply, ite_true] <;>
    (try rw [if_neg (by decide)]) <;>
    norm_num

private theorem onePos_hAP_0 (a b c : ℝ) (j : Fin 5) :
    (onePosMatrix a b c * onePosP) ⟨0, by decide⟩ j =
      (onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b)) ⟨0, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [onePosMatrix, onePosP, block32, Matrix.of_apply] <;>
    ring

private theorem onePos_hAP_1 (a b c : ℝ) (j : Fin 5) :
    (onePosMatrix a b c * onePosP) ⟨1, by decide⟩ j =
      (onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b)) ⟨1, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [onePosMatrix, onePosP, block32, Matrix.of_apply] <;>
    ring

private theorem onePos_hAP_2 (a b c : ℝ) (j : Fin 5) :
    (onePosMatrix a b c * onePosP) ⟨2, by decide⟩ j =
      (onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b)) ⟨2, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [onePosMatrix, onePosP, block32, Matrix.of_apply] <;>
    ring

private theorem onePos_hAP_3 (a b c : ℝ) (j : Fin 5) :
    (onePosMatrix a b c * onePosP) ⟨3, by decide⟩ j =
      (onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b)) ⟨3, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [onePosMatrix, onePosP, block32, traceS, Matrix.of_apply] <;>
    ring

private theorem onePos_hAP_4 (a b c : ℝ) (j : Fin 5) :
    (onePosMatrix a b c * onePosP) ⟨4, by decide⟩ j =
      (onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b)) ⟨4, by decide⟩ j := by
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [onePosMatrix, onePosP, block32, traceS, Matrix.of_apply] <;>
    ring

private theorem onePos_hAP (a b c : ℝ) :
    onePosMatrix a b c * onePosP =
      onePosP * block32 a a b (-2 * a) (2 * c) (3 * c) (1 + 2 * a + b) := by
  ext i j
  fin_cases i
  · exact onePos_hAP_0 a b c j
  · exact onePos_hAP_1 a b c j
  · exact onePos_hAP_2 a b c j
  · exact onePos_hAP_3 a b c j
  · exact onePos_hAP_4 a b c j

theorem onePosMatrix_charpoly (a b c : ℝ) (hc : c ^ 2 = (1 + 2 * a) * (-2 * a - b) / 6) :
    HasRepeatedPairSpectrum (onePosMatrix a b c) 1 a b := by
  unfold HasRepeatedPairSpectrum
  rw [charpoly_eq_of_conj onePos_hQP (onePos_hAP a b c), charpoly_block32]
  have hquad :
      (Polynomial.X - Polynomial.C (-2 * a)) * (Polynomial.X - Polynomial.C (1 + 2 * a + b)) -
        Polynomial.C (2 * c * (3 * c)) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C b) := by
    apply quad_charpoly_factor
    · ring
    · have h6c : 2 * c * (3 * c) = 6 * c ^ 2 := by ring
      rw [h6c, hc]
      ring
  rw [hquad]
  ring

theorem realize_one_pos_branch {a b : ℝ} (ha0 : a ≤ 0) (hab : b ≤ a)
    (hS : 0 ≤ traceS a b) : IsRealizable a b := by
  have h12a : 0 ≤ 1 + 2 * a := by
    simp only [traceS] at hS
    linarith
  have h2ab : 0 ≤ -2 * a - b := by linarith
  have hrad : 0 ≤ (1 + 2 * a) * (-2 * a - b) / 6 := by positivity
  let c : ℝ := Real.sqrt ((1 + 2 * a) * (-2 * a - b) / 6)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = (1 + 2 * a) * (-2 * a - b) / 6 := Real.sq_sqrt hrad
  refine ⟨onePosMatrix a b c, ⟨?_, ?_⟩, onePosMatrix_charpoly a b c hc_sq⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [onePosMatrix, Matrix.of_apply] <;>
      linarith

/-! ### Branch 3: Linear branch (`a > 0 > b`, `1 + a + 2b ≥ 0`) -/

/-- Explicit direct-sum realization `B ⊕ [a]` for the linear branch (Section 6,
lines 724–739). -/
noncomputable def linearBranchMatrix (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let d : ℝ := (1 + a + 2 * b) / 4
  let r : ℝ := (1 + a - 2 * b) / 4
  let q : ℝ := (1 - a) / 4
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => r
    | 0, 2 => q
    | 0, 3 => q
    | 1, 0 => r
    | 1, 1 => d
    | 1, 2 => q
    | 1, 3 => q
    | 2, 0 => q
    | 2, 1 => q
    | 2, 2 => d
    | 2, 3 => r
    | 3, 0 => q
    | 3, 1 => q
    | 3, 2 => r
    | 3, 3 => d
    | 4, 4 => a
    | _, _ => 0

private noncomputable def linearP : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 0 => 1
    | 2, 1 => -1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 1 => -1
    | 3, 3 => -1
    | 4, 4 => 1
    | _, _ => 0

private noncomputable def linearQ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 4
    | 0, 1 => 1 / 4
    | 0, 2 => 1 / 4
    | 0, 3 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 4
    | 1, 2 => -1 / 4
    | 1, 3 => -1 / 4
    | 2, 0 => 1 / 2
    | 2, 1 => -1 / 2
    | 3, 2 => 1 / 2
    | 3, 3 => -1 / 2
    | 4, 4 => 1
    | _, _ => 0

private theorem linear_hQP : linearQ * linearP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    dsimp only [linearQ, linearP, Matrix.of_apply] <;>
    simp only [Matrix.one_apply, ite_true] <;>
    (try rw [if_neg (by decide)]) <;>
    norm_num

private theorem linear_hAP (a b : ℝ) :
    linearBranchMatrix a b * linearP =
      linearP * Matrix.diagonal (fun i : Fin 5 =>
        match i.val with | 0 => 1 | 1 => a | 2 => b | 3 => b | _ => a) := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    simp only [linearBranchMatrix, linearP, Matrix.of_apply] <;>
    ring

theorem linearBranchMatrix_charpoly (a b : ℝ) :
    HasRepeatedPairSpectrum (linearBranchMatrix a b) 1 a b := by
  unfold HasRepeatedPairSpectrum
  rw [charpoly_eq_of_conj linear_hQP (linear_hAP a b), charpoly_diagonal_fin5]
  simp only [fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4]
  ring

theorem realize_linear_branch {a b : ℝ} (ha1 : a ≤ 1) (ha0 : 0 ≤ a) (hb0 : b ≤ 0)
    (hG : 0 ≤ 1 + a + 2 * b) : IsRealizable a b := by
  refine ⟨linearBranchMatrix a b, ⟨?_, ?_⟩, linearBranchMatrix_charpoly a b⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [linearBranchMatrix, Matrix.of_apply] <;>
      linarith

/-! ### Branch 4a: Curved circulant branch (`s ≥ √(at)`) -/

/-- Symmetric `5 × 5` circulant `circ(0, cc, dd, dd, cc)` plus rank-one Perron update
`((1 - ρ) / 5) J_5` (Section 6, lines 753–770). -/
noncomputable def circulantRealization (cc dd ρ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let j : ℝ := (1 - ρ) / 5
  Matrix.of fun i k =>
    match i.val, k.val with
    | 0, 0 => j
    | 0, 1 => cc + j
    | 0, 2 => dd + j
    | 0, 3 => dd + j
    | 0, 4 => cc + j
    | 1, 0 => cc + j
    | 1, 1 => j
    | 1, 2 => cc + j
    | 1, 3 => dd + j
    | 1, 4 => dd + j
    | 2, 0 => dd + j
    | 2, 1 => cc + j
    | 2, 2 => j
    | 2, 3 => cc + j
    | 2, 4 => dd + j
    | 3, 0 => dd + j
    | 3, 1 => dd + j
    | 3, 2 => cc + j
    | 3, 3 => j
    | 3, 4 => cc + j
    | 4, 0 => cc + j
    | 4, 1 => dd + j
    | 4, 2 => dd + j
    | 4, 3 => cc + j
    | _, _ => j

private noncomputable def circulantP (r5 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let φ1 : ℝ := (r5 - 1) / 4
  let φ2 : ℝ := -(r5 + 1) / 4
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => φ1
    | 0, 3 => 1
    | 0, 4 => φ2
    | 1, 0 => 1
    | 1, 1 => φ1
    | 1, 2 => 1
    | 1, 3 => φ2
    | 1, 4 => 1
    | 2, 0 => 1
    | 2, 1 => φ2
    | 2, 2 => φ1
    | 2, 3 => φ1
    | 2, 4 => φ2
    | 3, 0 => 1
    | 3, 1 => φ2
    | 3, 2 => φ2
    | 3, 3 => φ1
    | 3, 4 => φ1
    | 4, 0 => 1
    | 4, 1 => φ1
    | 4, 2 => φ2
    | 4, 3 => φ2
    | _, _ => φ1

private noncomputable def circulantQ (r5 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 5
    | 0, 1 => 1 / 5
    | 0, 2 => 1 / 5
    | 0, 3 => 1 / 5
    | 0, 4 => 1 / 5
    | 1, 0 => 2 / 5
    | 1, 1 => 0
    | 1, 2 => -2 / 5
    | 1, 3 => (1 - r5) / 5
    | 1, 4 => (-1 + r5) / 5
    | 2, 0 => 0
    | 2, 1 => 2 / 5
    | 2, 2 => (-1 + r5) / 5
    | 2, 3 => (1 - r5) / 5
    | 2, 4 => -2 / 5
    | 3, 0 => 2 / 5
    | 3, 1 => 0
    | 3, 2 => -2 / 5
    | 3, 3 => (1 + r5) / 5
    | 3, 4 => (-1 - r5) / 5
    | 4, 0 => 0
    | 4, 1 => 2 / 5
    | 4, 2 => (-1 - r5) / 5
    | 4, 3 => (1 + r5) / 5
    | _, _ => -2 / 5

private theorem circulant_hQP (r5 : ℝ) (hr5 : r5 ^ 2 = 5) :
    circulantQ r5 * circulantP r5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    dsimp only [circulantQ, circulantP, Matrix.of_apply] <;>
    simp only [Matrix.one_apply, ite_true] <;>
    (try rw [if_neg (by decide)]) <;>
    (try ring_nf) <;>
    (try simp only [hr5]) <;>
    ring

private theorem circulant_hAP_row (a t r5 : ℝ) (hr5 : r5 ^ 2 = 5) (i : Fin 5)
    (hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩) (j : Fin 5) :
    let s : ℝ := t - a
    let cc : ℝ := (s + (a + t) * r5 / 5) / 2
    let dd : ℝ := (s - (a + t) * r5 / 5) / 2
    (circulantRealization cc dd (2 * s) * circulantP r5) i j =
      (circulantP r5 * Matrix.diagonal (fun k : Fin 5 =>
        match k.val with | 0 => 1 | 1 => a | 2 => a | 3 => -t | _ => -t)) i j := by
  intro s cc dd
  rcases hi with rfl | rfl | rfl <;>
  · rw [Matrix.mul_diagonal]
    fin_cases j <;>
      rw [Matrix.mul_apply, sum_fin5] <;>
      simp only [circulantRealization, circulantP, s, cc, dd, Matrix.of_apply] <;>
      (try ring_nf) <;>
      (try simp only [hr5]) <;>
      ring

private theorem circulant_hAP_row2 (a t r5 : ℝ) (hr5 : r5 ^ 2 = 5) (i : Fin 5)
    (hi : i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩) (j : Fin 5) :
    let s : ℝ := t - a
    let cc : ℝ := (s + (a + t) * r5 / 5) / 2
    let dd : ℝ := (s - (a + t) * r5 / 5) / 2
    (circulantRealization cc dd (2 * s) * circulantP r5) i j =
      (circulantP r5 * Matrix.diagonal (fun k : Fin 5 =>
        match k.val with | 0 => 1 | 1 => a | 2 => a | 3 => -t | _ => -t)) i j := by
  intro s cc dd
  rcases hi with rfl | rfl <;>
  · rw [Matrix.mul_diagonal]
    fin_cases j <;>
      rw [Matrix.mul_apply, sum_fin5] <;>
      simp only [circulantRealization, circulantP, s, cc, dd, Matrix.of_apply] <;>
      (try ring_nf) <;>
      (try simp only [hr5]) <;>
      ring

private theorem circulant_hAP (a t r5 : ℝ) (hr5 : r5 ^ 2 = 5) :
    let s : ℝ := t - a
    let cc : ℝ := (s + (a + t) * r5 / 5) / 2
    let dd : ℝ := (s - (a + t) * r5 / 5) / 2
    circulantRealization cc dd (2 * s) * circulantP r5 =
      circulantP r5 * Matrix.diagonal (fun i : Fin 5 =>
        match i.val with | 0 => 1 | 1 => a | 2 => a | 3 => -t | _ => -t) := by
  intro s cc dd
  ext i j
  fin_cases i
  · exact circulant_hAP_row a t r5 hr5 ⟨0, by decide⟩ (Or.inl rfl) j
  · exact circulant_hAP_row a t r5 hr5 ⟨1, by decide⟩ (Or.inr (Or.inl rfl)) j
  · exact circulant_hAP_row a t r5 hr5 ⟨2, by decide⟩ (Or.inr (Or.inr rfl)) j
  · exact circulant_hAP_row2 a t r5 hr5 ⟨3, by decide⟩ (Or.inl rfl) j
  · exact circulant_hAP_row2 a t r5 hr5 ⟨4, by decide⟩ (Or.inr rfl) j

theorem circulantRealization_charpoly (a t r5 : ℝ) (hr5 : r5 ^ 2 = 5) :
    let s : ℝ := t - a
    let cc : ℝ := (s + (a + t) * r5 / 5) / 2
    let dd : ℝ := (s - (a + t) * r5 / 5) / 2
    HasRepeatedPairSpectrum (circulantRealization cc dd (2 * s)) 1 a (-t) := by
  intro s cc dd
  unfold HasRepeatedPairSpectrum
  rw [charpoly_eq_of_conj (circulant_hQP r5 hr5) (circulant_hAP a t r5 hr5), charpoly_diagonal_fin5]
  simp only [fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4]
  ring

theorem realize_circulant_branch {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (hS : 0 ≤ traceS a b) (hge : a * (-b) ≤ (-b - a) ^ 2) (hba : a < -b) :
    IsRealizable a b := by
  have _ : b < 0 := hb
  let t : ℝ := -b
  let s : ℝ := t - a
  let r5 : ℝ := Real.sqrt 5
  have hr5_pos : 0 < r5 := Real.sqrt_pos.mpr (by norm_num)
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := by simp only [t]; linarith
  have hs_pos : 0 < s := by simp only [s, t]; linarith
  let cc : ℝ := (s + (a + t) * r5 / 5) / 2
  let dd : ℝ := (s - (a + t) * r5 / 5) / 2
  have hdd_nn : 0 ≤ dd := by
    have hdiff : 5 * s ^ 2 - (a + t) ^ 2 = 4 * (s ^ 2 - a * t) := by simp only [s]; ring
    have hsq_le : ((a + t) * r5 / 5) ^ 2 ≤ s ^ 2 := by
      have h1 : ((a + t) * r5 / 5) ^ 2 = (a + t) ^ 2 / 5 := by
        calc ((a + t) * r5 / 5) ^ 2 = (a + t) ^ 2 * r5 ^ 2 / 25 := by ring
          _ = (a + t) ^ 2 * 5 / 25 := by rw [hr5_sq]
          _ = (a + t) ^ 2 / 5 := by ring
      have hs2 : a * t ≤ s ^ 2 := by simpa only [s, t] using hge
      have h5 : (a + t) ^ 2 ≤ 5 * s ^ 2 := by linarith [hdiff, hs2]
      rw [h1]
      linarith
    have hle : (a + t) * r5 / 5 ≤ s := by
      have hnn : 0 ≤ (a + t) * r5 / 5 := by positivity
      nlinarith
    simp only [dd]; linarith
  have hcc_nn : 0 ≤ cc := by
    have hpos : 0 ≤ (a + t) * r5 / 5 := by positivity
    simp only [cc]; linarith
  have h1rho : 0 ≤ 1 - 2 * s := by
    simp only [s, t, traceS] at hS ⊢
    linarith
  have hSpec : HasRepeatedPairSpectrum (circulantRealization cc dd (2 * s)) 1 a b := by
    have h := circulantRealization_charpoly a t r5 hr5_sq
    simpa only [t, neg_neg] using h
  refine ⟨circulantRealization cc dd (2 * s), ⟨?_, ?_⟩, hSpec⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [circulantRealization, Matrix.of_apply] <;>
      linarith

/-! ### Branch 4b: Curved Loewy–McDonald branch (`s ≤ √(at)`) -/

/-- The Loewy–McDonald matrix `L(x)` (Section 6, eq. (26)). -/
noncomputable def loewyMcDonaldMatrix (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 2 - 2 * x ^ 2
    | 0, 1 => 2 * x ^ 2
    | 0, 2 => 1 / 2
    | 1, 0 => 2 * x ^ 2
    | 1, 1 => 1 / 2 - 2 * x ^ 2
    | 1, 4 => 1 / 2
    | 2, 0 => 1 / 2
    | 2, 3 => x
    | 3, 2 => x
    | 3, 3 => 1 - 4 * x ^ 2
    | 3, 4 => x
    | 4, 1 => 1 / 2
    | 4, 3 => x
    | _, _ => 0

/-- Unnormalized Perron vector `(2x, 2x, 2x, 1, 2x)` of `L(x)` (Section 6, line 790). -/
noncomputable def loewyMcDonaldVec (x : ℝ) : Fin 5 → ℝ :=
  fun i => match i.val with | 3 => 1 | _ => 2 * x

/-- Rank-one updated Loewy–McDonald realization `ρ L(x) + (1 - ρ) u uᵀ` (Section 6,
line 813), written rationally in `ρ` and `x` via `u uᵀ = v vᵀ / (1 + 16 x^2)`. -/
noncomputable def loewyMcDonaldUpdated (ρ x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    ρ * loewyMcDonaldMatrix x i j +
      (1 - ρ) * (loewyMcDonaldVec x i * loewyMcDonaldVec x j) / (1 + 16 * x ^ 2)

theorem loewyMcDonald_perron (x : ℝ) :
    (loewyMcDonaldMatrix x).mulVec (loewyMcDonaldVec x) = loewyMcDonaldVec x := by
  funext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, loewyMcDonaldMatrix,
      loewyMcDonaldVec, Matrix.of_apply,
      fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;>
    ring

private noncomputable def lmP (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 2 * x
    | 0, 1 => 1
    | 0, 3 => 1
    | 1, 0 => 2 * x
    | 1, 1 => 1
    | 1, 3 => -1
    | 2, 0 => 2 * x
    | 2, 2 => 1
    | 2, 4 => 1
    | 3, 0 => 1
    | 3, 1 => -4 * x
    | 3, 2 => -4 * x
    | 4, 0 => 2 * x
    | 4, 2 => 1
    | 4, 4 => -1
    | _, _ => 0

private noncomputable def lmQ (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let D : ℝ := 1 + 16 * x ^ 2
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 2 * x / D
    | 0, 1 => 2 * x / D
    | 0, 2 => 2 * x / D
    | 0, 3 => 1 / D
    | 0, 4 => 2 * x / D
    | 1, 0 => (1 + 8 * x ^ 2) / (2 * D)
    | 1, 1 => (1 + 8 * x ^ 2) / (2 * D)
    | 1, 2 => -4 * x ^ 2 / D
    | 1, 3 => -2 * x / D
    | 1, 4 => -4 * x ^ 2 / D
    | 2, 0 => -4 * x ^ 2 / D
    | 2, 1 => -4 * x ^ 2 / D
    | 2, 2 => (1 + 8 * x ^ 2) / (2 * D)
    | 2, 3 => -2 * x / D
    | 2, 4 => (1 + 8 * x ^ 2) / (2 * D)
    | 3, 0 => 1 / 2
    | 3, 1 => -1 / 2
    | 4, 2 => 1 / 2
    | 4, 4 => -1 / 2
    | _, _ => 0

private theorem lm_hQP (x : ℝ) : lmQ x * lmP x = 1 := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, sum_fin5] <;>
    dsimp only [lmQ, lmP, Matrix.of_apply] <;>
    simp only [Matrix.one_apply, ite_true] <;>
    (try rw [if_neg (by decide)]) <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP_0 (ρ x : ℝ) (j : Fin 5) :
    (loewyMcDonaldUpdated ρ x * lmP x) ⟨0, by decide⟩ j =
      (lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0) ⟨0, by decide⟩ j := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, lmP, block122,
      Matrix.of_apply] <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP_1 (ρ x : ℝ) (j : Fin 5) :
    (loewyMcDonaldUpdated ρ x * lmP x) ⟨1, by decide⟩ j =
      (lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0) ⟨1, by decide⟩ j := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, lmP, block122,
      Matrix.of_apply] <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP_2 (ρ x : ℝ) (j : Fin 5) :
    (loewyMcDonaldUpdated ρ x * lmP x) ⟨2, by decide⟩ j =
      (lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0) ⟨2, by decide⟩ j := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, lmP, block122,
      Matrix.of_apply] <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP_3 (ρ x : ℝ) (j : Fin 5) :
    (loewyMcDonaldUpdated ρ x * lmP x) ⟨3, by decide⟩ j =
      (lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0) ⟨3, by decide⟩ j := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, lmP, block122,
      Matrix.of_apply] <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP_4 (ρ x : ℝ) (j : Fin 5) :
    (loewyMcDonaldUpdated ρ x * lmP x) ⟨4, by decide⟩ j =
      (lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0) ⟨4, by decide⟩ j := by
  have hd : 1 + 16 * x ^ 2 ≠ 0 := by positivity
  fin_cases j <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin5, sum_fin5] <;>
    simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, lmP, block122,
      Matrix.of_apply] <;>
    (try field_simp [hd]) <;>
    ring

private theorem lm_hAP (ρ x : ℝ) :
    loewyMcDonaldUpdated ρ x * lmP x =
      lmP x * block122 1
        (ρ / 2) (ρ / 2) (ρ * (1 - 8 * x ^ 2) / 2) (-4 * ρ * x ^ 2)
        (ρ * (1 - 8 * x ^ 2) / 2) (ρ / 2) (ρ / 2) 0 := by
  ext i j
  fin_cases i
  · exact lm_hAP_0 ρ x j
  · exact lm_hAP_1 ρ x j
  · exact lm_hAP_2 ρ x j
  · exact lm_hAP_3 ρ x j
  · exact lm_hAP_4 ρ x j

/-- Exact characteristic polynomial of `loewyMcDonaldUpdated ρ x` for arbitrary real `ρ, x`:
`(X - 1) (X^2 - ρ(1/2 - 4 x^2) X - ρ^2 / 4)^2`. -/
theorem loewyMcDonaldUpdated_charpoly (ρ x : ℝ) :
    (loewyMcDonaldUpdated ρ x).charpoly =
      (Polynomial.X - Polynomial.C 1) *
      (Polynomial.X ^ 2 - Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) * Polynomial.X -
        Polynomial.C (ρ ^ 2 / 4)) ^ 2 := by
  rw [charpoly_eq_of_conj (lm_hQP x) (lm_hAP ρ x), charpoly_block122]
  have hq1 :
      (Polynomial.X - Polynomial.C (ρ / 2)) * (Polynomial.X - Polynomial.C (-4 * ρ * x ^ 2)) -
        Polynomial.C (ρ / 2 * (ρ * (1 - 8 * x ^ 2) / 2)) =
      Polynomial.X ^ 2 - Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) * Polynomial.X -
        Polynomial.C (ρ ^ 2 / 4) := by
    have htr : Polynomial.C (ρ / 2) + Polynomial.C (-4 * ρ * x ^ 2) =
        Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) := by
      rw [← Polynomial.C_add]; congr 1; ring
    have hdet : Polynomial.C (ρ / 2) * Polynomial.C (-4 * ρ * x ^ 2) -
        Polynomial.C (ρ / 2 * (ρ * (1 - 8 * x ^ 2) / 2)) =
        -Polynomial.C (ρ ^ 2 / 4) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_neg]; congr 1; ring
    calc (Polynomial.X - Polynomial.C (ρ / 2)) * (Polynomial.X - Polynomial.C (-4 * ρ * x ^ 2)) -
          Polynomial.C (ρ / 2 * (ρ * (1 - 8 * x ^ 2) / 2))
        = Polynomial.X ^ 2 - (Polynomial.C (ρ / 2) + Polynomial.C (-4 * ρ * x ^ 2)) * Polynomial.X +
          (Polynomial.C (ρ / 2) * Polynomial.C (-4 * ρ * x ^ 2) -
            Polynomial.C (ρ / 2 * (ρ * (1 - 8 * x ^ 2) / 2))) := by ring
      _ = Polynomial.X ^ 2 - Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) * Polynomial.X +
          (-Polynomial.C (ρ ^ 2 / 4)) := by rw [htr, hdet]
      _ = Polynomial.X ^ 2 - Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) * Polynomial.X -
          Polynomial.C (ρ ^ 2 / 4) := by ring
  have hq2 :
      (Polynomial.X - Polynomial.C (ρ * (1 - 8 * x ^ 2) / 2)) * (Polynomial.X - Polynomial.C 0) -
        Polynomial.C (ρ / 2 * (ρ / 2)) =
      Polynomial.X ^ 2 - Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) * Polynomial.X -
        Polynomial.C (ρ ^ 2 / 4) := by
    have htr : Polynomial.C (ρ * (1 - 8 * x ^ 2) / 2) =
        Polynomial.C (ρ * (1 / 2 - 4 * x ^ 2)) := by congr 1; ring
    have hdet : Polynomial.C (ρ / 2 * (ρ / 2)) = Polynomial.C (ρ ^ 2 / 4) := by congr 1; ring
    rw [htr, hdet, map_zero]
    ring
  rw [hq1, hq2]
  ring

theorem realize_loewy_mcdonald_branch {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (hcurve : 0 ≤ 1 + 4 * a * b) (hle : (-b - a) ^ 2 ≤ a * (-b)) (hba : a < -b) :
    IsRealizable a b := by
  have _ : b < 0 := hb
  let t : ℝ := -b
  let s : ℝ := t - a
  have ht_pos : 0 < t := by simp only [t]; linarith
  have hs_pos : 0 < s := by simp only [s, t]; linarith
  have hat_pos : 0 < a * t := mul_pos ha ht_pos
  let ρ : ℝ := 2 * Real.sqrt (a * t)
  have hρ_pos : 0 < ρ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hat_pos)
  have hρ_sq : ρ ^ 2 = 4 * a * t := by
    calc ρ ^ 2 = 4 * Real.sqrt (a * t) ^ 2 := by simp only [ρ]; ring
      _ = 4 * (a * t) := by rw [Real.sq_sqrt hat_pos.le]
      _ = 4 * a * t := by ring
  have hρ_le_one : ρ ≤ 1 := by
    have h4at : 4 * a * t ≤ 1 := by
      have hneg : 4 * a * t = -(4 * a * b) := by simp only [t]; ring
      linarith
    nlinarith [hρ_pos, hρ_sq]
  have h2s_le_ρ : 2 * s ≤ ρ := by
    have hsq : (2 * s) ^ 2 ≤ ρ ^ 2 := by
      calc (2 * s) ^ 2 = 4 * (-b - a) ^ 2 := by simp only [s, t]; ring
        _ ≤ 4 * (a * (-b)) := by linarith [hle]
        _ = 4 * a * t := by simp only [t]; ring
        _ = ρ ^ 2 := hρ_sq.symm
    nlinarith [hs_pos, hρ_pos]
  have hrad_pos : 0 < 1 / 8 + s / (4 * ρ) := by positivity
  let x : ℝ := Real.sqrt (1 / 8 + s / (4 * ρ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hrad_pos
  have hx_sq : x ^ 2 = 1 / 8 + s / (4 * ρ) := Real.sq_sqrt hrad_pos.le
  have hx_sq_le : x ^ 2 ≤ 1 / 4 := by
    have hdiv : s / (4 * ρ) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ρ)]
      have hmul : (1 / 8 : ℝ) * (4 * ρ) = ρ / 2 := by ring
      linarith
    linarith
  have hSpec : HasRepeatedPairSpectrum (loewyMcDonaldUpdated ρ x) 1 a b := by
    unfold HasRepeatedPairSpectrum
    rw [loewyMcDonaldUpdated_charpoly]
    have hlin : ρ * (1 / 2 - 4 * x ^ 2) = a + b := by
      have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
      rw [hx_sq]
      field_simp [hρ_ne]
      simp only [s, t]
      ring
    have hconst : ρ ^ 2 / 4 = -(a * b) := by
      rw [hρ_sq]
      simp only [t]
      ring
    rw [hlin, hconst]
    have hfac :
        Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X - Polynomial.C (-(a * b)) =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
      rw [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul]
      ring
    rw [hfac]
    ring
  refine ⟨loewyMcDonaldUpdated ρ x, ⟨?_, ?_⟩, hSpec⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, Matrix.of_apply] <;>
      ring
  · intro i j
    have hL_nn : 0 ≤ loewyMcDonaldMatrix x i j := by
      fin_cases i <;> fin_cases j <;>
        simp only [loewyMcDonaldMatrix, Matrix.of_apply] <;>
        linarith only [hx_pos, hx_sq_le, sq_nonneg x]
    have hv_nn : ∀ k : Fin 5, 0 ≤ loewyMcDonaldVec x k := by
      intro k
      fin_cases k <;> simp only [loewyMcDonaldVec] <;> linarith
    have hden_pos : 0 < 1 + 16 * x ^ 2 := by positivity
    have h1ρ : 0 ≤ 1 - ρ := by linarith
    simp only [loewyMcDonaldUpdated, Matrix.of_apply]
    exact add_nonneg (mul_nonneg hρ_pos.le hL_nn)
      (div_nonneg (mul_nonneg h1ρ (mul_nonneg (hv_nn i) (hv_nn j))) hden_pos.le)

/-- Joining endpoint permutation `(0, 1, 4, 3, 2)` (0-based for `[1, 2, 5, 4, 3]` in
`check_curved_algebra.py` and Section 6, lines 816–818). -/
def joinEndpointPerm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 3
    | _ => 2
  invFun i :=
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- At the joining endpoint `s = √(at)` (`x = 1/2`), permuting `loewyMcDonaldUpdated ρ (1/2)`
by `joinEndpointPerm` gives identically the boundary circulant `circulantRealization (ρ / 2) 0 ρ`
(matching `check_curved_algebra.py`, lines 58–69). -/
theorem loewy_mcdonald_join_endpoint (ρ : ℝ) :
    (loewyMcDonaldUpdated ρ (1 / 2)).submatrix joinEndpointPerm joinEndpointPerm =
      circulantRealization (ρ / 2) 0 ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, joinEndpointPerm, Equiv.coe_fn_mk,
      loewyMcDonaldUpdated, loewyMcDonaldMatrix, loewyMcDonaldVec, circulantRealization,
      Matrix.of_apply, fin5_val_0, fin5_val_1, fin5_val_2, fin5_val_3, fin5_val_4] <;>
    ring

/-! ### Complete Sufficiency Theorem (Proposition 6.1) -/

/-- Proposition 6.1 (`prop:sufficiency`):
for every `1 ≥ a ≥ b ≥ -1` satisfying `criterion a b` (`1 + 2a + 2b ≥ 0` and
`1 + 4ab ≥ 0 ∨ 1 + a + 2b ≥ 0`), the spectrum `(1, a, a, b, b)` is realized by an
explicit `5 × 5` real symmetric entrywise nonnegative matrix. -/
theorem sufficiency {a b : ℝ} (ha1 : a ≤ 1) (hab : b ≤ a) (hb1 : -1 ≤ b)
    (hcrit : criterion a b) : IsRealizable a b := by
  have _ : -1 ≤ b := hb1
  by_cases hb0 : 0 ≤ b
  · exact ⟨diagRealization a b, realize_nonneg_branch hab hb0⟩
  · have hb_neg : b < 0 := lt_of_not_ge hb0
    by_cases ha0 : a ≤ 0
    · exact realize_one_pos_branch ha0 hab hcrit.1
    · have ha_pos : 0 < a := lt_of_not_ge ha0
      by_cases hG : 0 ≤ 1 + a + 2 * b
      · exact realize_linear_branch ha1 ha_pos.le hb_neg.le hG
      · have hG_neg : 1 + a + 2 * b < 0 := lt_of_not_ge hG
        have hcurve : 0 ≤ 1 + 4 * a * b := hcrit.2.resolve_right hG
        have hba : a < -b := by linarith
        by_cases hsplit : a * (-b) ≤ (-b - a) ^ 2
        · exact realize_circulant_branch ha_pos hb_neg hcrit.1 hsplit hba
        · have hle : (-b - a) ^ 2 ≤ a * (-b) := le_of_not_ge hsplit
          exact realize_loewy_mcdonald_branch ha_pos hb_neg hcurve hle hba

end SniepRepeatedPair
