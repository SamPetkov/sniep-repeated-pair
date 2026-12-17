/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial Helpers for 5×5 Matrices

This file provides clean, narrow-import lemmas for computing characteristic
polynomials of `5 × 5` matrices by similarity (`Q * P = 1` and `A * P = P * B`),
diagonal similarity, and block-diagonal reductions (`3 + 2` and `1 + 2 + 2`).
-/

namespace SniepRepeatedPair

open scoped Matrix

/-- Similarity preserves characteristic polynomials: if `Q * P = 1` and `A * P = P * B`,
then `A.charpoly = B.charpoly`. -/
theorem charpoly_eq_of_conj {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {A B P Q : Matrix n n R}
    (hQP : Q * P = 1) (hAP : A * P = P * B) : A.charpoly = B.charpoly := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  calc A.charpoly = (A * 1).charpoly := by rw [Matrix.mul_one]
    _ = (A * (P * Q)).charpoly := by rw [hPQ]
    _ = ((A * P) * Q).charpoly := by rw [Matrix.mul_assoc]
    _ = ((P * B) * Q).charpoly := by rw [hAP]
    _ = (P * (B * Q)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((B * Q) * P).charpoly := Matrix.charpoly_mul_comm P (B * Q)
    _ = (B * (Q * P)).charpoly := by rw [Matrix.mul_assoc]
    _ = (B * 1).charpoly := by rw [hQP]
    _ = B.charpoly := by rw [Matrix.mul_one]

/-- Diagonal similarity preserves characteristic polynomials: if `d i ≠ 0` for all `i`
and `A i j * d j = d i * B i j` for all `i, j`, then `A.charpoly = B.charpoly`. -/
theorem charpoly_diag_sim {A B : Matrix (Fin 5) (Fin 5) ℝ} (d : Fin 5 → ℝ)
    (hd : ∀ i, d i ≠ 0) (hAB : ∀ i j, A i j * d j = d i * B i j) :
    A.charpoly = B.charpoly := by
  refine charpoly_eq_of_conj (P := Matrix.diagonal d) (Q := Matrix.diagonal (fun i => (d i)⁻¹)) ?_ ?_
  · ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
      exact inv_mul_cancel₀ (hd i)
    · rw [if_neg h, if_neg h]
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hAB i j

/-- Characteristic polynomial of a block lower-triangular matrix. -/
theorem charpoly_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 C D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks]
  have h0 : -((0 : Matrix m n R).map Polynomial.C) = 0 := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.zero_apply, map_zero, neg_zero]
  rw [h0, Matrix.det_fromBlocks_zero₁₂, ← Matrix.charpoly, ← Matrix.charpoly]

/-- Characteristic polynomial of a `1 × 1` matrix. -/
theorem charpoly_fin_one {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    if_pos rfl]

/-- Characteristic polynomial of a `2 × 2` matrix. -/
theorem charpoly_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) * (Polynomial.X - Polynomial.C (A 1 1)) -
      Polynomial.C (A 0 1 * A 1 0) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, ite_true,
    if_neg h01, if_neg h10, zero_sub, neg_mul_neg, Polynomial.C_mul]

/-- Characteristic polynomial of a `3 × 3` diagonal matrix. -/
theorem charpoly_diagonal_fin3 {R : Type*} [CommRing R] (d : Fin 3 → R) :
    (Matrix.diagonal d).charpoly =
      (Polynomial.X - Polynomial.C (d 0)) *
      (Polynomial.X - Polynomial.C (d 1)) *
      (Polynomial.X - Polynomial.C (d 2)) := by
  have hcm : (Matrix.diagonal d).charmatrix =
      Matrix.diagonal (fun i : Fin 3 => Polynomial.X - Polynomial.C (d i)) := by
    ext i j
    rw [Matrix.charmatrix_apply]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply, ite_true]
    · simp only [Matrix.diagonal_apply, if_neg h, map_zero, sub_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Characteristic polynomial of a `5 × 5` diagonal matrix. -/
theorem charpoly_diagonal_fin5 {R : Type*} [CommRing R] (d : Fin 5 → R) :
    (Matrix.diagonal d).charpoly =
      (Polynomial.X - Polynomial.C (d 0)) *
      (Polynomial.X - Polynomial.C (d 1)) *
      (Polynomial.X - Polynomial.C (d 2)) *
      (Polynomial.X - Polynomial.C (d 3)) *
      (Polynomial.X - Polynomial.C (d 4)) := by
  have hcm : (Matrix.diagonal d).charmatrix =
      Matrix.diagonal (fun i : Fin 5 => Polynomial.X - Polynomial.C (d i)) := by
    ext i j
    rw [Matrix.charmatrix_apply]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply, ite_true]
    · simp only [Matrix.diagonal_apply, if_neg h, map_zero, sub_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal, Fin.prod_univ_five]

/-- Factoring a `2 × 2` characteristic polynomial from its trace and determinant. -/
theorem quad_charpoly_factor (a11 a12 a21 a22 r1 r2 : ℝ)
    (htr : a11 + a22 = r1 + r2)
    (hdet : a11 * a22 - a12 * a21 = r1 * r2) :
    (Polynomial.X - Polynomial.C a11) * (Polynomial.X - Polynomial.C a22) -
      Polynomial.C (a12 * a21) =
    (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
  have h1 : Polynomial.C a11 + Polynomial.C a22 = Polynomial.C r1 + Polynomial.C r2 := by
    rw [← Polynomial.C_add, ← Polynomial.C_add, htr]
  have h2 : Polynomial.C a11 * Polynomial.C a22 - Polynomial.C (a12 * a21) =
      Polynomial.C r1 * Polynomial.C r2 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_mul, hdet]
  calc (Polynomial.X - Polynomial.C a11) * (Polynomial.X - Polynomial.C a22) -
        Polynomial.C (a12 * a21)
      = Polynomial.X ^ 2 - (Polynomial.C a11 + Polynomial.C a22) * Polynomial.X +
        (Polynomial.C a11 * Polynomial.C a22 - Polynomial.C (a12 * a21)) := by ring
    _ = Polynomial.X ^ 2 - (Polynomial.C r1 + Polynomial.C r2) * Polynomial.X +
        Polynomial.C r1 * Polynomial.C r2 := by rw [h1, h2]
    _ = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by ring

/-- Explicit equivalence `Fin 3 ⊕ Fin 2 ≃ Fin 5` for `3 + 2` block matrices. -/
def equiv32 : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun
    | Sum.inl i =>
      match i.val with
      | 0 => 0
      | 1 => 1
      | _ => 2
    | Sum.inr j =>
      match j.val with
      | 0 => 3
      | _ => 4
  invFun i :=
    match i.val with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inr 0
    | _ => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Explicit `5 × 5` block-diagonal matrix `diag(d0, d1, d2) ⊕ [[a11, a12], [a21, a22]]`. -/
noncomputable def block32 (d0 d1 d2 a11 a12 a21 a22 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => d0
    | 1, 1 => d1
    | 2, 2 => d2
    | 3, 3 => a11
    | 3, 4 => a12
    | 4, 3 => a21
    | 4, 4 => a22
    | _, _ => 0

/-- Exact characteristic polynomial of `block32`. -/
theorem charpoly_block32 (d0 d1 d2 a11 a12 a21 a22 : ℝ) :
    (block32 d0 d1 d2 a11 a12 a21 a22).charpoly =
      (Polynomial.X - Polynomial.C d0) *
      (Polynomial.X - Polynomial.C d1) *
      (Polynomial.X - Polynomial.C d2) *
      ((Polynomial.X - Polynomial.C a11) * (Polynomial.X - Polynomial.C a22) -
        Polynomial.C (a12 * a21)) := by
  let D1 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal fun i => match i.val with | 0 => d0 | 1 => d1 | _ => d2
  let D2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => a11
      | 0, 1 => a12
      | 1, 0 => a21
      | _, _ => a22
  have hre : block32 d0 d1 d2 a11 a12 a21 a22 =
      Matrix.reindex equiv32 equiv32 (Matrix.fromBlocks D1 0 0 D2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block32, D1, D2, equiv32, Matrix.reindex_apply, Matrix.fromBlocks]
  rw [hre, Matrix.charpoly_reindex, charpoly_fromBlocks_zero₁₂,
    charpoly_diagonal_fin3, charpoly_fin_two]
  rfl

/-- Explicit equivalence `Fin 1 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 5` for `1 + 2 + 2` block matrices. -/
def equiv122 : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 5 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) =>
      match i.val with
      | 0 => 1
      | _ => 2
    | Sum.inr (Sum.inr j) =>
      match j.val with
      | 0 => 3
      | _ => 4
  invFun i :=
    match i.val with
    | 0 => Sum.inl 0
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inl 1)
    | 3 => Sum.inr (Sum.inr 0)
    | _ => Sum.inr (Sum.inr 1)
  left_inv := by
    rintro (i | (i | i)) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Explicit `5 × 5` block-diagonal matrix `[d0] ⊕ [[a11, a12], [a21, a22]] ⊕ [[b11, b12], [b21, b22]]`. -/
noncomputable def block122 (d0 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => d0
    | 1, 1 => a11
    | 1, 2 => a12
    | 2, 1 => a21
    | 2, 2 => a22
    | 3, 3 => b11
    | 3, 4 => b12
    | 4, 3 => b21
    | 4, 4 => b22
    | _, _ => 0

/-- Exact characteristic polynomial of `block122`. -/
theorem charpoly_block122 (d0 a11 a12 a21 a22 b11 b12 b21 b22 : ℝ) :
    (block122 d0 a11 a12 a21 a22 b11 b12 b21 b22).charpoly =
      (Polynomial.X - Polynomial.C d0) *
      (((Polynomial.X - Polynomial.C a11) * (Polynomial.X - Polynomial.C a22) -
        Polynomial.C (a12 * a21)) *
       ((Polynomial.X - Polynomial.C b11) * (Polynomial.X - Polynomial.C b22) -
        Polynomial.C (b12 * b21))) := by
  let M0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => d0
  let M1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => a11
      | 0, 1 => a12
      | 1, 0 => a21
      | _, _ => a22
  let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => b11
      | 0, 1 => b12
      | 1, 0 => b21
      | _, _ => b22
  have hre : block122 d0 a11 a12 a21 a22 b11 b12 b21 b22 =
      Matrix.reindex equiv122 equiv122
        (Matrix.fromBlocks M0 0 0 (Matrix.fromBlocks M1 0 0 M2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block122, M0, M1, M2, equiv122, Matrix.reindex_apply, Matrix.fromBlocks]
  rw [hre, Matrix.charpoly_reindex, charpoly_fromBlocks_zero₁₂,
    charpoly_fromBlocks_zero₁₂, charpoly_fin_one, charpoly_fin_two, charpoly_fin_two]
  rfl

end SniepRepeatedPair
