/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Support Reduction Lemmas (Section 3)

This file formalizes the algebraic components of Section 3 of `paper/main.tex`:
- The `H`-support matrix pattern (eq. (9)) and weighted five-cycle support predicate;
- Convex-combination exclusion in Lemma 3.1 (lines 242–250);
- Commutation `A X = X A` from skew-symmetric trace orthogonality in Lemma 3.2
  (lines 309–315);
- Proposition 3.4 (`prop:support`): reduction of both connected pentagon subgraphs
  (the five-cycle and the five-vertex path) to a weighted five-cycle or the explicit
  `H`-pattern eq. (9).
-/

namespace SniepRepeatedPair

open scoped Matrix

/-- A `5 × 5` symmetric nonnegative matrix whose positive off-diagonal support is the
standard five-cycle `(0,1,2,3,4)` (all five diagonal entries may be nonzero). -/
def IsWeightedFiveCycle (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  IsSymmNonneg A ∧ ∀ i : Fin 5, 0 < A i (i + 1) ∧ A i (i + 2) = 0

/-- The explicit `H`-support matrix pattern from Proposition 3.4, eq. (9):
```
  [ d,  x0, 0,  0,  x4 ]
  [ x0, 0,  x1, z,  0  ]
  [ 0,  x1, f,  x2, 0  ]
  [ 0,  z,  x2, 0,  x3 ]
  [ x4, 0,  0,  x3, e  ]
```
-/
noncomputable def hSupportMatrix (d e f z x0 x1 x2 x3 x4 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => d
    | 0, 1 => x0
    | 0, 4 => x4
    | 1, 0 => x0
    | 1, 2 => x1
    | 1, 3 => z
    | 2, 1 => x1
    | 2, 2 => f
    | 2, 3 => x2
    | 3, 1 => z
    | 3, 2 => x2
    | 3, 4 => x3
    | 4, 0 => x4
    | 4, 3 => x3
    | 4, 4 => e
    | _, _ => 0

theorem hSupportMatrix_isSymm (d e f z x0 x1 x2 x3 x4 : ℝ) :
    (hSupportMatrix d e f z x0 x1 x2 x3 x4).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hSupportMatrix_isSymmNonneg {d e f z x0 x1 x2 x3 x4 : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) :
    IsSymmNonneg (hSupportMatrix d e f z x0 x1 x2 x3 x4) := by
  refine ⟨hSupportMatrix_isSymm d e f z x0 x1 x2 x3 x4, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [hSupportMatrix, Matrix.of_apply] <;>
    first | exact le_rfl | assumption

/-- When `z = 0` and all five cycle edges are positive, the `H`-support matrix is a
weighted five-cycle. -/
theorem hSupportMatrix_isWeightedFiveCycle_of_z_eq_zero {d e f x0 x1 x2 x3 x4 : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4) :
    IsWeightedFiveCycle (hSupportMatrix d e f 0 x0 x1 x2 x3 x4) := by
  refine ⟨hSupportMatrix_isSymmNonneg hd he hf le_rfl hx0.le hx1.le hx2.le hx3.le hx4.le, ?_⟩
  intro i
  fin_cases i <;>
    exact ⟨by simp [hSupportMatrix]; assumption, by rfl⟩

/-- Algebraic convex-combination exclusion from Lemma 3.1 (lines 242–250):
if `A ≥ 0`, `A i i < a`, `v > 0`, and every vector `y` orthogonal to `v` and both columns
of `U` satisfies `(A *ᵥ y) i = a * y i`, then no frame point `g i = U i / v i` is a convex
combination of `{g j : j ≠ i}`. -/
theorem convex_comb_exclusion {A : Matrix (Fin 5) (Fin 5) ℝ} {v : Fin 5 → ℝ}
    {U : Fin 5 → Fin 2 → ℝ} {a : ℝ} {i : Fin 5} {θ : Fin 5 → ℝ}
    (hA_nonneg : ∀ r c, 0 ≤ A r c)
    (hA_diag : A i i < a)
    (hv_pos : ∀ k, 0 < v k)
    (hEig : ∀ y : Fin 5 → ℝ,
      (∑ k : Fin 5, v k * y k = 0) →
      (∀ c : Fin 2, ∑ k : Fin 5, U k c * y k = 0) →
      (A.mulVec y) i = a * y i)
    (hθ_nonneg : ∀ j, j ≠ i → 0 ≤ θ j)
    (hθ_sum : ∑ j ∈ Finset.univ.erase i, θ j = 1)
    (hconv : ∀ c : Fin 2,
      U i c / v i = ∑ j ∈ Finset.univ.erase i, θ j * (U j c / v j)) :
    False := by
  let y : Fin 5 → ℝ := fun k => if k = i then (v i)⁻¹ else -(θ k / v k)
  have hy_i : y i = (v i)⁻¹ := by simp only [y, if_pos rfl]
  have hy_ne : ∀ j, j ≠ i → y j = -(θ j / v j) := fun j hj => by simp only [y, if_neg hj]
  have hv_orth : ∑ k : Fin 5, v k * y k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy_i]
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have h1 : v i * (v i)⁻¹ = 1 := mul_inv_cancel₀ hvi
    have h2 : ∑ j ∈ Finset.univ.erase i, v j * y j =
        -(∑ j ∈ Finset.univ.erase i, θ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hvj : v j ≠ 0 := (hv_pos j).ne'
      rw [hy_ne j hji]
      calc v j * -(θ j / v j) = -(θ j * (v j * (v j)⁻¹)) := by ring
        _ = -(θ j * 1) := by rw [mul_inv_cancel₀ hvj]
        _ = -θ j := by ring
    rw [h1, h2, hθ_sum, add_neg_cancel]
  have hU_orth : ∀ c : Fin 2, ∑ k : Fin 5, U k c * y k = 0 := by
    intro c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy_i]
    have h2 : ∑ j ∈ Finset.univ.erase i, U j c * y j =
        -(∑ j ∈ Finset.univ.erase i, θ j * (U j c / v j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hy_ne j (Finset.ne_of_mem_erase hj)]
      ring
    rw [h2, ← hconv c]
    ring
  have heig_i : (A.mulVec y) i = a * y i := hEig y hv_orth hU_orth
  have hle : (A.mulVec y) i ≤ A i i * y i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, A i j * y j ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [hy_ne j hji]
      have h1 : 0 ≤ θ j / v j := div_nonneg (hθ_nonneg j hji) (hv_pos j).le
      have h2 : 0 ≤ A i j * (θ j / v j) := mul_nonneg (hA_nonneg i j) h1
      rw [mul_neg]
      linarith
    linarith
  have hyi_pos : 0 < y i := by
    rw [hy_i]
    exact inv_pos.mpr (hv_pos i)
  have hlt : A i i * y i < a * y i := mul_lt_mul_of_pos_right hA_diag hyi_pos
  linarith

/-- Algebraic commutation step from Lemma 3.2 (lines 309–315):
if `A` and `X` are real symmetric `5 × 5` matrices and `tr(X (K A - A K)) = 0` for
every skew-symmetric matrix `K`, then `A * X = X * A`. -/
theorem commute_of_trace_skew_eq_zero {A X : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A.IsSymm) (hX : X.IsSymm)
    (horth : ∀ K : Matrix (Fin 5) (Fin 5) ℝ, Kᵀ = -K → (X * (K * A - A * K)).trace = 0) :
    A * X = X * A := by
  let S : Matrix (Fin 5) (Fin 5) ℝ := A * X - X * A
  have hS_skew : Sᵀ = -S := by
    simp only [S, Matrix.transpose_sub, Matrix.transpose_mul, hA.eq, hX.eq, neg_sub]
  have htr_id : ∀ K : Matrix (Fin 5) (Fin 5) ℝ,
      (X * (K * A - A * K)).trace = (S * K).trace := by
    intro K
    calc (X * (K * A - A * K)).trace
        = (X * (K * A) - X * (A * K)).trace := by rw [mul_sub]
      _ = (X * (K * A)).trace - (X * (A * K)).trace := Matrix.trace_sub _ _
      _ = ((X * K) * A).trace - ((X * A) * K).trace := by rw [Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (A * (X * K)).trace - ((X * A) * K).trace := by rw [Matrix.trace_mul_comm (X * K) A]
      _ = ((A * X) * K).trace - ((X * A) * K).trace := by rw [← Matrix.mul_assoc A X K]
      _ = ((A * X) * K - (X * A) * K).trace := (Matrix.trace_sub _ _).symm
      _ = (S * K).trace := by rw [← sub_mul]
  have hSS_tr : (S * S).trace = 0 := by
    rw [← htr_id S]
    exact horth S hS_skew
  have hsum : ∑ i : Fin 5, ∑ k : Fin 5, (S i k) ^ 2 = 0 := by
    have hneg : (S * S).trace = -(∑ i : Fin 5, ∑ k : Fin 5, (S i k) ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have hki : S k i = -S i k := by
        have h := congrFun (congrFun hS_skew i) k
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
      rw [hki]
      ring
    linarith
  have hS0 : S = 0 := by
    ext i j
    have hrow_nonneg : ∀ r : Fin 5, 0 ≤ ∑ k : Fin 5, (S r k) ^ 2 :=
      fun r => Finset.sum_nonneg fun k _ => sq_nonneg (S r k)
    have hrow_le : ∑ k : Fin 5, (S i k) ^ 2 ≤ ∑ r : Fin 5, ∑ k : Fin 5, (S r k) ^ 2 :=
      Finset.single_le_sum (fun r _ => hrow_nonneg r) (Finset.mem_univ i)
    have hrow_zero : ∑ k : Fin 5, (S i k) ^ 2 = 0 :=
      le_antisymm (by linarith) (hrow_nonneg i)
    have hsq_le : (S i j) ^ 2 ≤ ∑ k : Fin 5, (S i k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (S i k)) (Finset.mem_univ j)
    have hsq_zero : (S i j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_zero
  exact sub_eq_zero.mp hS0

/-- Permutation `i ↦ 2 * i (mod 5)` sending nonneighbors of a pentagon to adjacent
vertices of the complementary five-cycle. -/
def doubleMod5Perm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | _ => 3
  invFun i :=
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Proposition 3.4 (`prop:support`), five-cycle case (lines 407–411):
if `A` is symmetric nonnegative, vanishes on the pentagon edges `(i, i+1)`, and is
strictly positive on all nonneighbor pairs `(i, i+2)`, then `A` is permutation similar
to a weighted five-cycle. -/
theorem prop_support_cycle_case {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hSN : IsSymmNonneg A)
    (hedge : ∀ i : Fin 5, A i (i + 1) = 0)
    (hnon : ∀ i : Fin 5, 0 < A i (i + 2)) :
    ∃ B : Matrix (Fin 5) (Fin 5) ℝ, IsPermSimilar A B ∧ IsWeightedFiveCycle B := by
  let B := A.submatrix doubleMod5Perm doubleMod5Perm
  have hsim : IsPermSimilar A B := ⟨doubleMod5Perm, rfl⟩
  refine ⟨B, hsim, hsim.isSymmNonneg hSN, ?_⟩
  intro i
  have hsym := Matrix.IsSymm.ext_iff.mp hSN.1
  fin_cases i
  · exact ⟨by simpa [B, doubleMod5Perm] using hnon 0,
      by simpa [B, doubleMod5Perm] using (hsym 4 0).trans (hedge 4)⟩
  · exact ⟨by simpa [B, doubleMod5Perm] using hnon 2,
      by simpa [B, doubleMod5Perm] using (hsym 1 2).trans (hedge 1)⟩
  · exact ⟨by simpa [B, doubleMod5Perm] using hnon 4,
      by simpa [B, doubleMod5Perm] using (hsym 3 4).trans (hedge 3)⟩
  · exact ⟨by simpa [B, doubleMod5Perm] using hnon 1,
      by simpa [B, doubleMod5Perm] using (hsym 0 1).trans (hedge 0)⟩
  · exact ⟨by simpa [B, doubleMod5Perm] using hnon 3,
      by simpa [B, doubleMod5Perm] using (hsym 2 3).trans (hedge 2)⟩

/-- Permutation `(3, 0, 2, 4, 1)` (0-based for `(4, 1, 3, 5, 2)` in Proposition 3.4,
line 429) mapping a five-path complementary support into the `H`-pattern eq. (9). -/
def pathToHPerm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 4
    | _ => 1
  invFun i :=
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 0
    | _ => 3
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Symmetric `5 × 5` path-supported multiplier matrix `X` with diagonal entries
`l0, …, l4` and path edge weights `q1, q2, q3, q4` along `0–1–2–3–4`. -/
noncomputable def pathMultiplierMatrix (l0 l1 l2 l3 l4 q1 q2 q3 q4 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => l0
    | 0, 1 => q1
    | 1, 0 => q1
    | 1, 1 => l1
    | 1, 2 => q2
    | 2, 1 => q2
    | 2, 2 => l2
    | 2, 3 => q3
    | 3, 2 => q3
    | 3, 3 => l3
    | 3, 4 => q4
    | 4, 3 => q4
    | 4, 4 => l4
    | _, _ => 0

/-- Proposition 3.4 (`prop:support`), five-vertex path case (lines 413–430):
if `A` is symmetric nonnegative, strictly positive on all five nonneighbor positions
`(0,2), (0,3), (1,3), (1,4), (2,4)`, complementary (`A ∘ X = 0`) to a nonnegative
path-supported multiplier `X` with positive path weights `q1, q2, q3, q4 > 0`, and
commutes with `X`, then `A` is permutation similar (via `pathToHPerm`) to
`hSupportMatrix d e f z x0 x1 x2 x3 x4` with `d, e, f, z ≥ 0` and `x0, …, x4 > 0`. -/
theorem prop_support_path_case {A : Matrix (Fin 5) (Fin 5) ℝ}
    {l0 l1 l2 l3 l4 q1 q2 q3 q4 : ℝ}
    (hSN : IsSymmNonneg A)
    (hl2 : 0 ≤ l2)
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4)
    (hA02 : 0 < A 0 2) (hA03 : 0 < A 0 3) (hA13 : 0 < A 1 3)
    (hA14 : 0 < A 1 4) (hA24 : 0 < A 2 4)
    (hcomp : ∀ i j : Fin 5, A i j * pathMultiplierMatrix l0 l1 l2 l3 l4 q1 q2 q3 q4 i j = 0)
    (hcomm : A * pathMultiplierMatrix l0 l1 l2 l3 l4 q1 q2 q3 q4 =
      pathMultiplierMatrix l0 l1 l2 l3 l4 q1 q2 q3 q4 * A) :
    A.submatrix pathToHPerm pathToHPerm =
      hSupportMatrix (A 3 3) (A 1 1) (A 2 2) (A 0 4)
        (A 0 3) (A 0 2) (A 2 4) (A 1 4) (A 1 3) ∧
    l1 = 0 ∧ l3 = 0 ∧ 0 < l0 ∧ 0 < l4 ∧
    0 ≤ A 3 3 ∧ 0 ≤ A 1 1 ∧ 0 ≤ A 2 2 ∧ 0 ≤ A 0 4 ∧
    0 < A 0 3 ∧ 0 < A 0 2 ∧ 0 < A 2 4 ∧ 0 < A 1 4 ∧ 0 < A 1 3 := by
  have hsym := Matrix.IsSymm.ext_iff.mp hSN.1
  -- The four path entries of A vanish by complementarity.
  have hA01 : A 0 1 = 0 := by
    have h := hcomp 0 1
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hq1.ne'
  have hA12 : A 1 2 = 0 := by
    have h := hcomp 1 2
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hq2.ne'
  have hA23 : A 2 3 = 0 := by
    have h := hcomp 2 3
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hq3.ne'
  have hA34 : A 3 4 = 0 := by
    have h := hcomp 3 4
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hq4.ne'
  have hA10 : A 1 0 = 0 := (hsym 0 1).trans hA01
  have hA21 : A 2 1 = 0 := (hsym 1 2).trans hA12
  have hA32 : A 3 2 = 0 := (hsym 2 3).trans hA23
  have hA43 : A 4 3 = 0 := (hsym 3 4).trans hA34
  -- Commutation at (0, 1) gives A 0 0 * q1 + A 0 2 * q2 = q1 * A 1 1, so A 1 1 > 0 and l1 = 0.
  have hc01 : A 0 0 * q1 + A 0 2 * q2 = q1 * A 1 1 := by
    have h := congrFun (congrFun hcomm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, pathMultiplierMatrix, Matrix.of_apply,
      hA01, mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  have hA11_pos : 0 < A 1 1 := by
    have h1 : 0 ≤ A 0 0 * q1 := mul_nonneg (hSN.2 0 0) hq1.le
    have h2 : 0 < A 0 2 * q2 := mul_pos hA02 hq2
    have h3 : 0 < q1 * A 1 1 := by linarith [hc01]
    by_contra hle
    have h4 : q1 * A 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq1.le (le_of_not_gt hle)
    linarith
  have hl1_eq : l1 = 0 := by
    have h := hcomp 1 1
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_left hA11_pos.ne'
  -- Commutation at (3, 4) gives A 3 3 > 0 and l3 = 0.
  have hc34 : A 3 3 * q4 = q3 * A 2 4 + q4 * A 4 4 := by
    have h := congrFun (congrFun hcomm 3) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five, pathMultiplierMatrix, Matrix.of_apply,
      hA34, mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  have hA33_pos : 0 < A 3 3 := by
    have h1 : 0 < q3 * A 2 4 := mul_pos hq3 hA24
    have h2 : 0 ≤ q4 * A 4 4 := mul_nonneg hq4.le (hSN.2 4 4)
    have h3 : 0 < A 3 3 * q4 := by linarith [hc34]
    by_contra hle
    have h4 : A 3 3 * q4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hq4.le
    linarith
  have hl3_eq : l3 = 0 := by
    have h := hcomp 3 3
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_left hA33_pos.ne'
  -- Commutation at (0, 2) gives A 0 2 * l2 + A 0 3 * q3 = l0 * A 0 2, so l0 > 0 and A 0 0 = 0.
  have hc02 : A 0 2 * l2 + A 0 3 * q3 = l0 * A 0 2 := by
    have h := congrFun (congrFun hcomm 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_five, pathMultiplierMatrix, Matrix.of_apply,
      hA01, hA12, mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  have hl0_pos : 0 < l0 := by
    have h1 : 0 ≤ A 0 2 * l2 := mul_nonneg hA02.le hl2
    have h2 : 0 < A 0 3 * q3 := mul_pos hA03 hq3
    have h3 : 0 < l0 * A 0 2 := by linarith [hc02]
    by_contra hle
    have h4 : l0 * A 0 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hA02.le
    linarith
  have hA00 : A 0 0 = 0 := by
    have h := hcomp 0 0
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hl0_pos.ne'
  -- Commutation at (2, 4) gives A 2 4 * l4 = q2 * A 1 4 + l2 * A 2 4, so l4 > 0 and A 4 4 = 0.
  have hc24 : A 2 4 * l4 = q2 * A 1 4 + l2 * A 2 4 := by
    have h := congrFun (congrFun hcomm 2) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five, pathMultiplierMatrix, Matrix.of_apply,
      hA23, hA34, mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  have hl4_pos : 0 < l4 := by
    have h1 : 0 < q2 * A 1 4 := mul_pos hq2 hA14
    have h2 : 0 ≤ l2 * A 2 4 := mul_nonneg hl2 hA24.le
    have h3 : 0 < A 2 4 * l4 := by linarith [hc24]
    by_contra hle
    have h4 : A 2 4 * l4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA24.le (le_of_not_gt hle)
    linarith
  have hA44 : A 4 4 = 0 := by
    have h := hcomp 4 4
    dsimp only [pathMultiplierMatrix, Matrix.of_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hl4_pos.ne'
  refine ⟨?_, hl1_eq, hl3_eq, hl0_pos, hl4_pos,
    hSN.2 3 3, hSN.2 1 1, hSN.2 2 2, hSN.2 0 4, hA03, hA02, hA24, hA14, hA13⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, pathToHPerm, hSupportMatrix, Matrix.of_apply,
      Equiv.coe_fn_mk]
  all_goals first
    | rfl
    | exact hA00
    | exact hA44
    | exact hA01
    | exact hA10
    | exact hA12
    | exact hA21
    | exact hA23
    | exact hA32
    | exact hA34
    | exact hA43
    | exact hsym _ _

end SniepRepeatedPair
