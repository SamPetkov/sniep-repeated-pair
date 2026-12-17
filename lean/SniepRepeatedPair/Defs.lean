/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the 5×5 Repeated-Pair SNIEP

This file defines the repeated-pair spectrum `(1, a, a, b, b)` in dimension five,
the trace functional `S = 1 + 2a + 2b`, the realizability criterion (eq. (3) of
`paper/main.tex`), symmetric entrywise nonnegativity, permutation similarity,
and elementary Section 2 domain and trace-power inequalities.
-/

namespace SniepRepeatedPair

open scoped Matrix

/-- Trace functional `S = 1 + 2a + 2b` for the repeated-pair spectrum `(1, a, a, b, b)`
(Section 1, eq. (2)). -/
noncomputable def traceS (a b : ℝ) : ℝ := 1 + 2 * a + 2 * b

/-- The repeated-pair realizability criterion (Section 1, eq. (3)):
`S ≥ 0` together with `1 + 4ab ≥ 0` or `1 + a + 2b ≥ 0`. -/
def criterion (a b : ℝ) : Prop :=
  0 ≤ traceS a b ∧ (0 ≤ 1 + 4 * a * b ∨ 0 ≤ 1 + a + 2 * b)

/-- A `5 × 5` real matrix is symmetric and entrywise nonnegative. -/
def IsSymmNonneg (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  A.IsSymm ∧ ∀ i j : Fin 5, 0 ≤ A i j

/-- A `5 × 5` real matrix has repeated-pair characteristic polynomial
`(X - l) (X - a)^2 (X - b)^2`, encoding spectrum `(l, a, a, b, b)` with algebraic
multiplicity. -/
def HasRepeatedPairSpectrum (A : Matrix (Fin 5) (Fin 5) ℝ) (l a b : ℝ) : Prop :=
  A.charpoly =
    (Polynomial.X - Polynomial.C l) *
    (Polynomial.X - Polynomial.C a) ^ 2 *
    (Polynomial.X - Polynomial.C b) ^ 2

/-- Existence of a real symmetric entrywise nonnegative `5 × 5` realization of
`(1, a, a, b, b)`. -/
def IsRealizable (a b : ℝ) : Prop :=
  ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSymmNonneg A ∧ HasRepeatedPairSpectrum A 1 a b

/-- Two `5 × 5` matrices are permutation similar if one is obtained from the other
by simultaneously relabeling rows and columns by a permutation `σ : Equiv.Perm (Fin 5)`. -/
def IsPermSimilar (A B : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), B = A.submatrix σ σ

/-- The `5 × 5` permutation matrix associated to `σ : Equiv.Perm (Fin 5)`. -/
noncomputable def permMatrix (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- Simultaneous relabeling `A.submatrix σ σ` coincides with orthogonal conjugation
`P_σ A P_σᵀ` by the permutation matrix `permMatrix σ`. -/
theorem submatrix_eq_perm_conj (A : Matrix (Fin 5) (Fin 5) ℝ) (σ : Equiv.Perm (Fin 5)) :
    A.submatrix σ σ = permMatrix σ * A * (permMatrix σ)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl, one_mul]
    · intro k _ hk
      have hk' : σ i ≠ k := Ne.symm hk
      rw [if_neg hk', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ (σ i)) h
  · intro k _ hk
    have hk' : σ j ≠ k := Ne.symm hk
    rw [if_neg hk', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (σ j)) h

theorem IsPermSimilar.refl (A : Matrix (Fin 5) (Fin 5) ℝ) : IsPermSimilar A A :=
  ⟨Equiv.refl (Fin 5), by ext i j; rfl⟩

theorem IsPermSimilar.symm {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (h : IsPermSimilar A B) : IsPermSimilar B A := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ.symm, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem IsPermSimilar.trans {A B C : Matrix (Fin 5) (Fin 5) ℝ}
    (hAB : IsPermSimilar A B) (hBC : IsPermSimilar B C) : IsPermSimilar A C := by
  rcases hAB with ⟨σ, rfl⟩
  rcases hBC with ⟨τ, rfl⟩
  refine ⟨τ.trans σ, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply]

theorem IsPermSimilar.isSymmNonneg {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (hsim : IsPermSimilar A B) (hA : IsSymmNonneg A) : IsSymmNonneg B := by
  rcases hsim with ⟨σ, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm.ext_iff]
    intro i j
    simp only [Matrix.submatrix_apply]
    exact Matrix.IsSymm.ext_iff.mp hA.1 (σ i) (σ j)
  · intro i j
    exact hA.2 (σ i) (σ j)

theorem IsPermSimilar.charpoly_eq {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (hsim : IsPermSimilar A B) : B.charpoly = A.charpoly := by
  rcases hsim with ⟨σ, rfl⟩
  have hre : A.submatrix σ σ = Matrix.reindex σ.symm σ.symm A := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm]
  rw [hre]
  exact Matrix.charpoly_reindex σ.symm A

theorem IsPermSimilar.hasRepeatedPairSpectrum {A B : Matrix (Fin 5) (Fin 5) ℝ}
    {l a b : ℝ} (hsim : IsPermSimilar A B) (hA : HasRepeatedPairSpectrum A l a b) :
    HasRepeatedPairSpectrum B l a b := by
  unfold HasRepeatedPairSpectrum at *
  rw [hsim.charpoly_eq, hA]

/-- Permutation similarity preserves the sum of squares of diagonal entries. -/
theorem IsPermSimilar.diag_sq_sum_eq {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (hsim : IsPermSimilar A B) :
    ∑ i : Fin 5, (B i i) ^ 2 = ∑ i : Fin 5, (A i i) ^ 2 := by
  rcases hsim with ⟨σ, rfl⟩
  simp only [Matrix.submatrix_apply]
  exact Equiv.sum_comp σ (fun i => (A i i) ^ 2)

/-- Section 2 domain reduction (eqs. (4)–(5)): simultaneous strict failure of both
alternatives in eq. (3) for `b ≤ a` and `-1 ≤ b` forces `0 < a < -b ≤ 1`,
`4 a (-b) > 1`, `1 + a - 2(-b) < 0`, and `a < 1`. -/
theorem strict_domain_of_criterion_failure {a b : ℝ}
    (hab : b ≤ a) (hb1 : -1 ≤ b)
    (hcurve : 1 + 4 * a * b < 0) (hline : 1 + a + 2 * b < 0) :
    0 < a ∧ a < -b ∧ -b ≤ 1 ∧ 1 < 4 * a * (-b) ∧ 1 + a - 2 * (-b) < 0 ∧ a < 1 := by
  have ha_pos : 0 < a := by
    by_cases h : 0 < a
    · exact h
    · have ha_le : a ≤ 0 := le_of_not_gt h
      have hb_le : b ≤ 0 := le_trans hab ha_le
      have hmul : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos ha_le hb_le
      linarith
  have ha_lt_neg_b : a < -b := by linarith
  have ha_lt_one : a < 1 := by linarith
  have h4at : 1 < 4 * a * (-b) := by
    have hmul : 4 * a * (-b) = -(4 * a * b) := by ring
    linarith
  exact ⟨ha_pos, ha_lt_neg_b, by linarith, h4at, by linarith, ha_lt_one⟩

/-- Product of two entrywise nonnegative `5 × 5` matrices is entrywise nonnegative. -/
theorem mul_nonneg_entry {A B : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Every natural power of an entrywise nonnegative `5 × 5` matrix is entrywise nonnegative. -/
theorem pow_nonneg_entry {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h]; exact zero_le_one
    · rw [if_neg h]
  | succ n ih =>
    rw [pow_succ]
    exact mul_nonneg_entry ih hA

/-- The trace of any natural power of an entrywise nonnegative `5 × 5` matrix is nonnegative. -/
theorem trace_pow_nonneg_of_nonneg {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : 0 ≤ (A ^ k).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_nonneg fun i _ => pow_nonneg_entry hA k i i

/-- The trace of an entrywise nonnegative `5 × 5` matrix is nonnegative. -/
theorem trace_nonneg_of_nonneg {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ A.trace := by
  simpa only [pow_one] using trace_pow_nonneg_of_nonneg hA 1

/-- Section 2 trace-zero cubic obstruction (inside Lemma 2.1): if `l + 2a - 2t = 0`
with `a < t`, `l ≤ 1`, and `4at > 1`, then `l^3 + 2a^3 - 2t^3 = 6s(s^2 - at) < 0`. -/
theorem trace_cube_neg_of_trace_zero {l a t : ℝ}
    (hl1 : l ≤ 1) (hat : a < t) (h4at : 1 < 4 * a * t)
    (hT : l + 2 * a - 2 * t = 0) :
    l ^ 3 + 2 * a ^ 3 - 2 * t ^ 3 < 0 := by
  have hs_pos : 0 < t - a := by linarith
  have hl_eq : l = 2 * (t - a) := by linarith
  have hfactor : l ^ 3 + 2 * a ^ 3 - 2 * t ^ 3 =
      6 * (t - a) * ((t - a) ^ 2 - a * t) := by
    rw [hl_eq]
    ring
  have hsq : (t - a) ^ 2 < a * t := by
    have hl_sq : l ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [hfactor]
  nlinarith

end SniepRepeatedPair
