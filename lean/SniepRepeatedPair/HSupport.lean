/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import SniepRepeatedPair.SpectralAlgebra
import SniepRepeatedPair.SupportReduction
import SniepRepeatedPair.CycleObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An Exact Certificate for the H Support (Section 5 & Appendix A)

This file formalizes Section 5 and Appendix A of `paper/main.tex`:
- Reflection symmetry `reflectHPerm` reducing `H`-support matrices to `d ≥ e`;
- The exact convex-combination identity eq. (23) (`h_support_convex_identity`);
- Lemma 5.1 (`lem:H-bound`): `h_support_bound` proving
  `p ≤ max (1/4) (τ * (τ + h))` for every `H`-support realization with spectrum
  `(1, μ, μ, ν, ν)` (`0 < μ < -ν < 1`) and positive unit Perron vector;
- The strictness clause `h_support_chord_zero_on_arc` used in Theorem 7.2 (lines 952–958):
  when `p = 1/4` and `τ < μ`, the chord `z` must vanish;
- Completion of Theorem 1.1 on both reduced supports
  (`no_cycle_or_h_support_in_excluded_region`, lines 655–667).
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ k : Fin 5, f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ :=
  Fin.sum_univ_five f

private theorem hSupport_entry_eqs {d e f z x0 x1 x2 x3 x4 h p κ : ℝ} {u : Fin 5 → ℝ}
    (hq : ∀ i j : Fin 5,
      ((hSupportMatrix d e f z x0 x1 x2 x3 x4) ^ 2) i j +
        h * hSupportMatrix d e f z x0 x1 x2 x3 x4 i j =
        p * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j + κ * (u i * u j)) :
    x0 * (d + h) = κ * (u 0 * u 1) ∧
    x3 * (e + h) = κ * (u 3 * u 4) ∧
    x4 * (d + e + h) = κ * (u 0 * u 4) ∧
    x0 * x1 = κ * (u 0 * u 2) ∧
    x2 * x3 = κ * (u 2 * u 4) ∧
    (f + h) * x1 + z * x2 = κ * (u 1 * u 2) ∧
    (f + h) * x2 + z * x1 = κ * (u 2 * u 3) ∧
    x0 * x4 + z * x3 = κ * (u 1 * u 4) ∧
    x4 * x3 + z * x0 = κ * (u 0 * u 3) ∧
    h * z + x1 * x2 = κ * (u 1 * u 3) ∧
    x1 ^ 2 + x2 ^ 2 + f ^ 2 + h * f = p + κ * (u 2 * u 2) := by
  let M := hSupportMatrix d e f z x0 x1 x2 x3 x4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc x0 * (d + h) = (M ^ 2) ⟨0, by decide⟩ ⟨1, by decide⟩ + h * M ⟨0, by decide⟩ ⟨1, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 1 + κ * (u 0 * u 1) := hq 0 1
      _ = κ * (u 0 * u 1) := by
          simp only [Matrix.one_apply, if_neg (by decide : (0 : Fin 5) ≠ 1)]; ring
  · calc x3 * (e + h) = (M ^ 2) ⟨3, by decide⟩ ⟨4, by decide⟩ + h * M ⟨3, by decide⟩ ⟨4, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 3 4 + κ * (u 3 * u 4) := hq 3 4
      _ = κ * (u 3 * u 4) := by
          simp only [Matrix.one_apply, if_neg (by decide : (3 : Fin 5) ≠ 4)]; ring
  · calc x4 * (d + e + h) = (M ^ 2) ⟨0, by decide⟩ ⟨4, by decide⟩ + h * M ⟨0, by decide⟩ ⟨4, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 4 + κ * (u 0 * u 4) := hq 0 4
      _ = κ * (u 0 * u 4) := by
          simp only [Matrix.one_apply, if_neg (by decide : (0 : Fin 5) ≠ 4)]; ring
  · calc x0 * x1 = (M ^ 2) ⟨0, by decide⟩ ⟨2, by decide⟩ + h * M ⟨0, by decide⟩ ⟨2, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 2 + κ * (u 0 * u 2) := hq 0 2
      _ = κ * (u 0 * u 2) := by
          simp only [Matrix.one_apply, if_neg (by decide : (0 : Fin 5) ≠ 2)]; ring
  · calc x2 * x3 = (M ^ 2) ⟨2, by decide⟩ ⟨4, by decide⟩ + h * M ⟨2, by decide⟩ ⟨4, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 4 + κ * (u 2 * u 4) := hq 2 4
      _ = κ * (u 2 * u 4) := by
          simp only [Matrix.one_apply, if_neg (by decide : (2 : Fin 5) ≠ 4)]; ring
  · calc (f + h) * x1 + z * x2 = (M ^ 2) ⟨1, by decide⟩ ⟨2, by decide⟩ + h * M ⟨1, by decide⟩ ⟨2, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 2 + κ * (u 1 * u 2) := hq 1 2
      _ = κ * (u 1 * u 2) := by
          simp only [Matrix.one_apply, if_neg (by decide : (1 : Fin 5) ≠ 2)]; ring
  · calc (f + h) * x2 + z * x1 = (M ^ 2) ⟨2, by decide⟩ ⟨3, by decide⟩ + h * M ⟨2, by decide⟩ ⟨3, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 3 + κ * (u 2 * u 3) := hq 2 3
      _ = κ * (u 2 * u 3) := by
          simp only [Matrix.one_apply, if_neg (by decide : (2 : Fin 5) ≠ 3)]; ring
  · calc x0 * x4 + z * x3 = (M ^ 2) ⟨1, by decide⟩ ⟨4, by decide⟩ + h * M ⟨1, by decide⟩ ⟨4, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 4 + κ * (u 1 * u 4) := hq 1 4
      _ = κ * (u 1 * u 4) := by
          simp only [Matrix.one_apply, if_neg (by decide : (1 : Fin 5) ≠ 4)]; ring
  · calc x4 * x3 + z * x0 = (M ^ 2) ⟨0, by decide⟩ ⟨3, by decide⟩ + h * M ⟨0, by decide⟩ ⟨3, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 3 + κ * (u 0 * u 3) := hq 0 3
      _ = κ * (u 0 * u 3) := by
          simp only [Matrix.one_apply, if_neg (by decide : (0 : Fin 5) ≠ 3)]; ring
  · calc h * z + x1 * x2 = (M ^ 2) ⟨1, by decide⟩ ⟨3, by decide⟩ + h * M ⟨1, by decide⟩ ⟨3, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 3 + κ * (u 1 * u 3) := hq 1 3
      _ = κ * (u 1 * u 3) := by
          simp only [Matrix.one_apply, if_neg (by decide : (1 : Fin 5) ≠ 3)]; ring
  · calc x1 ^ 2 + x2 ^ 2 + f ^ 2 + h * f = (M ^ 2) ⟨2, by decide⟩ ⟨2, by decide⟩ + h * M ⟨2, by decide⟩ ⟨2, by decide⟩ := by
          rw [sq M, Matrix.mul_apply, sum_fin5]
          simp only [M, hSupportMatrix, Matrix.of_apply]; ring
      _ = p * (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 2 + κ * (u 2 * u 2) := hq 2 2
      _ = p + κ * (u 2 * u 2) := by
          simp only [Matrix.one_apply, ite_true]; ring

/-- Reflection permutation `i ↦ 4 - i` on `Fin 5` swapping `(d, e)`, `(x0, x3)`,
`(x1, x2)` while preserving `f, x4, z` in the `H`-support pattern eq. (9). -/
def reflectHPerm : Equiv.Perm (Fin 5) where
  toFun i :=
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | _ => 0
  invFun i :=
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | _ => 0
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem hSupportMatrix_reflect (d e f z x0 x1 x2 x3 x4 : ℝ) :
    (hSupportMatrix d e f z x0 x1 x2 x3 x4).submatrix reflectHPerm reflectHPerm =
      hSupportMatrix e d f z x3 x2 x1 x0 x4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Core `d ≥ e` certificate for the `H`-support matrix (Section 5, eqs. (14)–(24) and
Appendix A): derives the exact identity eq. (23) and the convex bound eq. (24). -/
theorem h_support_core_of_ge {d e f z x0 x1 x2 x3 x4 μ ν : ℝ} {u : Fin 5 → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hz : 0 ≤ z) (hde : e ≤ d)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hμ : 0 < μ) (hμν : μ < -ν) (hν : -ν < 1)
    (hSpec : HasRepeatedPairSpectrum (hSupportMatrix d e f z x0 x1 x2 x3 x4) 1 μ ν)
    (hu_pos : ∀ i : Fin 5, 0 < u i)
    (hu_unit : ∑ i : Fin 5, u i ^ 2 = 1)
    (hu_eig : (hSupportMatrix d e f z x0 x1 x2 x3 x4).mulVec u = (1 : ℝ) • u) :
    let h : ℝ := -(μ + ν)
    let p : ℝ := -(μ * ν)
    let τ : ℝ := 1 - 2 * h
    let γ : ℝ := f + h
    let δ : ℝ := d + e + h
    let θ : ℝ := z * u 3 / ((e + h) * u 1)
    0 ≤ θ ∧ θ < 1 ∧
    p = γ * δ * (1 - θ) + d * (d + h) * θ +
        (γ * e * (e + h) / (γ + (d - e) * θ)) * θ * (1 - θ) ∧
    p ≤ (1 - θ) * (1 / 4) + θ * (τ * (τ + h)) := by
  intro h p τ γ δ θ
  have _ : 0 < x1 := hx1
  have _ : 0 < x2 := hx2
  have _ : 0 < x4 := hx4
  let M := hSupportMatrix d e f z x0 x1 x2 x3 x4
  have hSymm : M.IsSymm := hSupportMatrix_isSymm d e f z x0 x1 x2 x3 x4
  have hh_pos : 0 < h := by simp only [h]; linarith
  let κ : ℝ := (1 - μ) * (1 - ν)
  have hκ_pos : 0 < κ := mul_pos (by linarith) (by linarith)
  let α : ℝ := d + h
  let β : ℝ := e + h
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  -- Trace relation τ = d + e + f and γ + δ = 1 (eq. (16)).
  have hτ_eq : d + e + f = τ := by
    have htr := trace_eq_of_repeated_pair hSymm hSpec
    rw [Matrix.trace, sum_fin5] at htr
    simp only [M, Matrix.diag, hSupportMatrix, Matrix.of_apply] at htr
    simp only [τ, h]
    linarith only [htr]
  have hγδ_sum : γ + δ = 1 := by
    simp only [γ, δ, τ, h] at hτ_eq ⊢
    linarith
  -- Quadratic spectral identity M^2 + h M = p I + κ u uᵀ (eq. (14)).
  have hquad := quadratic_spectral_identity hSymm hSpec hu_eig hu_unit
  have hq : ∀ i j : Fin 5,
      (M ^ 2) i j + h * M i j =
        p * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j + κ * (u i * u j) := by
    intro i j
    have heq := congrFun (congrFun hquad i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul] at heq
    have hsub : (M ^ 2) i j + h * M i j - p * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j =
        κ * (u i * u j) := by
      calc (M ^ 2) i j + h * M i j - p * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j
          = (M ^ 2) i j - (μ + ν) * M i j + μ * ν * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j := by
            simp only [h, p]; ring
        _ = (1 - μ) * (1 - ν) * (u i * u j) := heq
        _ = κ * (u i * u j) := rfl
    linarith
  -- Extract the 11 entrywise equations listed in Appendix A.
  obtain ⟨h01, h34, h04, h02, h24, h12, h23, h14, h03, h13, h22⟩ := hSupport_entry_eqs hq
  change x0 * α = κ * (u 0 * u 1) at h01
  change x3 * β = κ * (u 3 * u 4) at h34
  change x4 * δ = κ * (u 0 * u 4) at h04
  change γ * x1 + z * x2 = κ * (u 1 * u 2) at h12
  change γ * x2 + z * x1 = κ * (u 2 * u 3) at h23
  -- Denominator-free forms of eq. (19): x1 * u 1 = α * u 2 and x2 * u 3 = β * u 2.
  have hx1u1 : x1 * u 1 = α * u 2 := by
    have hmul : x0 * (x1 * u 1) = x0 * (α * u 2) := by
      calc x0 * (x1 * u 1) = (x0 * x1) * u 1 := by ring
        _ = (κ * (u 0 * u 2)) * u 1 := by rw [h02]
        _ = (κ * (u 0 * u 1)) * u 2 := by ring
        _ = (x0 * α) * u 2 := by rw [← h01]
        _ = x0 * (α * u 2) := by ring
    exact mul_left_cancel₀ hx0.ne' hmul
  have hx2u3 : x2 * u 3 = β * u 2 := by
    have hmul : x3 * (x2 * u 3) = x3 * (β * u 2) := by
      calc x3 * (x2 * u 3) = (x2 * x3) * u 3 := by ring
        _ = (κ * (u 2 * u 4)) * u 3 := by rw [h24]
        _ = (κ * (u 3 * u 4)) * u 2 := by ring
        _ = (x3 * β) * u 2 := by rw [← h34]
        _ = x3 * (β * u 2) := by ring
    exact mul_left_cancel₀ hx3.ne' hmul
  -- Define R_i = κ u_i^2 and η = z u_1 / (α u_3) (eq. (20)).
  let R : Fin 5 → ℝ := fun i => κ * u i ^ 2
  have hR_pos : ∀ i : Fin 5, 0 < R i := fun i => mul_pos hκ_pos (sq_pos_of_pos (hu_pos i))
  let η : ℝ := z * u 1 / (α * u 3)
  have hθ_nonneg : 0 ≤ θ :=
    div_nonneg (mul_nonneg hz (hu_pos 3).le) (mul_pos hβ_pos (hu_pos 1)).le
  have hη_nonneg : 0 ≤ η :=
    div_nonneg (mul_nonneg hz (hu_pos 1).le) (mul_pos hα_pos (hu_pos 3)).le
  have hzu3 : z * u 3 = β * u 1 * θ := by
    have hβne : e + h ≠ 0 := hβ_pos.ne'
    have hu1ne : u 1 ≠ 0 := (hu_pos 1).ne'
    simp only [θ, β]
    field_simp [hβne, hu1ne]
  have hzu1 : z * u 1 = α * u 3 * η := by
    have hαne : α ≠ 0 := hα_pos.ne'
    have hu3ne : u 3 ≠ 0 := (hu_pos 3).ne'
    simp only [η]
    field_simp [hαne, hu3ne]
  -- Eq. (21): formulas for R 1, R 3, R 0, R 4.
  have hR1 : R 1 = α * (γ + β * η) := by
    have hmul : R 1 * (u 2 * u 3) = α * (γ + β * η) * (u 2 * u 3) := by
      calc R 1 * (u 2 * u 3) = (κ * (u 1 * u 2)) * (u 1 * u 3) := by simp only [R]; ring
        _ = (γ * x1 + z * x2) * (u 1 * u 3) := by rw [← h12]
        _ = γ * (x1 * u 1) * u 3 + (z * u 1) * (x2 * u 3) := by ring
        _ = γ * (α * u 2) * u 3 + (α * u 3 * η) * (β * u 2) := by rw [hx1u1, hzu1, hx2u3]
        _ = α * (γ + β * η) * (u 2 * u 3) := by ring
    exact mul_right_cancel₀ (mul_pos (hu_pos 2) (hu_pos 3)).ne' hmul
  have hR3 : R 3 = β * (γ + α * θ) := by
    have hmul : R 3 * (u 1 * u 2) = β * (γ + α * θ) * (u 1 * u 2) := by
      calc R 3 * (u 1 * u 2) = (κ * (u 2 * u 3)) * (u 1 * u 3) := by simp only [R]; ring
        _ = (γ * x2 + z * x1) * (u 1 * u 3) := by rw [← h23]
        _ = γ * (x2 * u 3) * u 1 + (z * u 3) * (x1 * u 1) := by ring
        _ = γ * (β * u 2) * u 1 + (β * u 1 * θ) * (α * u 2) := by rw [hx2u3, hzu3, hx1u1]
        _ = β * (γ + α * θ) * (u 1 * u 2) := by ring
    exact mul_right_cancel₀ (mul_pos (hu_pos 1) (hu_pos 2)).ne' hmul
  have hR0 : R 0 = α * δ * (1 - θ) := by
    have hpos : 0 < κ * u 1 * u 3 * u 4 :=
      mul_pos (mul_pos (mul_pos hκ_pos (hu_pos 1)) (hu_pos 3)) (hu_pos 4)
    have hmul : (R 0 + α * δ * θ) * (κ * u 1 * u 3 * u 4) =
        (α * δ) * (κ * u 1 * u 3 * u 4) := by
      calc (R 0 + α * δ * θ) * (κ * u 1 * u 3 * u 4)
          = (κ * (u 0 * u 1)) * (κ * (u 0 * u 4)) * u 3 +
              α * δ * (β * u 1 * θ) * ((κ * (u 3 * u 4)) / β) := by
              have hβne : β ≠ 0 := hβ_pos.ne'
              simp only [R]; field_simp [hβne]
        _ = (x0 * α) * (x4 * δ) * u 3 + α * δ * (z * u 3) * x3 := by
              have hβne : β ≠ 0 := hβ_pos.ne'
              have hx3' : κ * (u 3 * u 4) / β = x3 := by
                rw [← h34]; field_simp [hβne]
              rw [← h01, ← h04, ← hzu3, hx3']
        _ = α * δ * (x0 * x4 + z * x3) * u 3 := by ring
        _ = α * δ * (κ * (u 1 * u 4)) * u 3 := by rw [h14]
        _ = (α * δ) * (κ * u 1 * u 3 * u 4) := by ring
    have hsum : R 0 + α * δ * θ = α * δ := mul_right_cancel₀ hpos.ne' hmul
    have hdist : α * δ * (1 - θ) = α * δ - α * δ * θ := by ring
    linarith only [hsum, hdist]
  have hθ_lt_one : θ < 1 := by
    have hR0_pos : 0 < R 0 := hR_pos 0
    have hαδ_pos : 0 < α * δ := mul_pos hα_pos hδ_pos
    have h1 : 0 < 1 - θ := pos_of_mul_pos_right (hR0 ▸ hR0_pos) hαδ_pos.le
    linarith only [h1]
  -- Eq. (22): γ * (θ - η) = (d - e) * θ * η.
  have hθη_rel : γ * (θ - η) = (d - e) * θ * η := by
    have hbal : θ * (β * R 1) = η * (α * R 3) := by
      calc θ * (β * R 1) = κ * (β * u 1 * θ) * u 1 := by simp only [R]; ring
        _ = κ * (z * u 3) * u 1 := by rw [← hzu3]
        _ = κ * (z * u 1) * u 3 := by ring
        _ = κ * (α * u 3 * η) * u 3 := by rw [hzu1]
        _ = η * (α * R 3) := by simp only [R]; ring
    rw [hR1, hR3] at hbal
    have hmul : (α * β) * (θ * (γ + β * η)) = (α * β) * (η * (γ + α * θ)) := by
      calc (α * β) * (θ * (γ + β * η)) = θ * (β * (α * (γ + β * η))) := by ring
        _ = η * (α * (β * (γ + α * θ))) := hbal
        _ = (α * β) * (η * (γ + α * θ)) := by ring
    have heq : θ * (γ + β * η) = η * (γ + α * θ) :=
      mul_left_cancel₀ (mul_pos hα_pos hβ_pos).ne' hmul
    calc γ * (θ - η)
        = θ * (γ + β * η) - η * (γ + α * θ) + (d - e) * θ * η := by simp only [α, β]; ring
      _ = (d - e) * θ * η := by rw [heq]; ring
  have hden_pos : 0 < γ + (d - e) * θ := by
    have hprod : 0 ≤ (d - e) * θ := mul_nonneg (by linarith only [hde]) hθ_nonneg
    linarith only [hγ_pos, hprod]
  have hη_eq : η = γ * θ / (γ + (d - e) * θ) := by
    have hne : γ + (d - e) * θ ≠ 0 := hden_pos.ne'
    rw [eq_div_iff hne]
    calc η * (γ + (d - e) * θ)
        = γ * θ - (γ * (θ - η) - (d - e) * θ * η) := by ring
      _ = γ * θ := by rw [hθη_rel]; ring
  -- Eq. (23a)/(23b): R 2 = (γ + β * η) * (γ + d * θ) = (γ + α * θ) * (γ + e * η).
  have hR2_a : R 2 = (γ + β * η) * (γ + d * θ) := by
    have hmul : (α * β) * R 2 = (α * β) * ((γ + β * η) * (γ + d * θ)) := by
      have hchord : h * β * θ * R 1 + α * β * R 2 = R 1 * R 3 := by
        calc h * β * θ * R 1 + α * β * R 2
            = h * κ * (β * u 1 * θ) * u 1 + κ * (α * u 2) * (β * u 2) := by
              simp only [R]; ring
          _ = h * κ * (z * u 3) * u 1 + κ * (x1 * u 1) * (x2 * u 3) := by
              rw [← hzu3, ← hx1u1, ← hx2u3]
          _ = κ * (h * z + x1 * x2) * (u 1 * u 3) := by ring
          _ = κ * (κ * (u 1 * u 3)) * (u 1 * u 3) := by rw [h13]
          _ = R 1 * R 3 := by simp only [R]; ring
      rw [hR1, hR3] at hchord
      have hαd : α - h = d := by simp only [α]; ring
      calc (α * β) * R 2
          = α * (γ + β * η) * (β * (γ + α * θ)) - h * β * θ * (α * (γ + β * η)) := by
            linarith only [hchord]
        _ = (α * β) * ((γ + β * η) * (γ + (α - h) * θ)) := by ring
        _ = (α * β) * ((γ + β * η) * (γ + d * θ)) := by rw [hαd]
    exact mul_left_cancel₀ (mul_pos hα_pos hβ_pos).ne' hmul
  have hR2_b : R 2 = (γ + α * θ) * (γ + e * η) := by
    rw [hR2_a]
    have hdiff : (γ + β * η) * (γ + d * θ) - (γ + α * θ) * (γ + e * η) =
        -h * (γ * (θ - η) - (d - e) * θ * η) := by
      simp only [α, β]; ring
    have hzero : -h * (γ * (θ - η) - (d - e) * θ * η) = 0 := by rw [hθη_rel]; ring
    linarith only [hdiff, hzero]
  -- Eq. (24a): x1^2 = α * (γ + d * θ) and x2^2 = β * (γ + e * η).
  have hx1_sq : x1 ^ 2 = α * (γ + d * θ) := by
    have hmul : R 1 * x1 ^ 2 = R 1 * (α * (γ + d * θ)) := by
      calc R 1 * x1 ^ 2 = κ * (x1 * u 1) ^ 2 := by simp only [R]; ring
        _ = κ * (α * u 2) ^ 2 := by rw [hx1u1]
        _ = α ^ 2 * R 2 := by simp only [R]; ring
        _ = α ^ 2 * ((γ + β * η) * (γ + d * θ)) := by rw [hR2_a]
        _ = (α * (γ + β * η)) * (α * (γ + d * θ)) := by ring
        _ = R 1 * (α * (γ + d * θ)) := by rw [← hR1]
    exact mul_left_cancel₀ (hR_pos 1).ne' hmul
  have hx2_sq : x2 ^ 2 = β * (γ + e * η) := by
    have hmul : R 3 * x2 ^ 2 = R 3 * (β * (γ + e * η)) := by
      calc R 3 * x2 ^ 2 = κ * (x2 * u 3) ^ 2 := by simp only [R]; ring
        _ = κ * (β * u 2) ^ 2 := by rw [hx2u3]
        _ = β ^ 2 * R 2 := by simp only [R]; ring
        _ = β ^ 2 * ((γ + α * θ) * (γ + e * η)) := by rw [hR2_b]
        _ = (β * (γ + α * θ)) * (β * (γ + e * η)) := by ring
        _ = R 3 * (β * (γ + e * η)) := by rw [← hR3]
    exact mul_left_cancel₀ (hR_pos 3).ne' hmul
  -- Eq. (22)/(23): exact convex identity for p.
  have hp_pre : p = γ * δ * (1 - θ) + d * α * θ + e * β * η * (1 - θ) := by
    have hR2_u2 : κ * (u 2 * u 2) = R 2 := by simp only [R]; ring
    have hp_raw : p = x1 ^ 2 + x2 ^ 2 + f ^ 2 + h * f - R 2 := by linarith only [h22, hR2_u2]
    rw [hp_raw, hx1_sq, hx2_sq, hR2_a]
    have hdiff :
        α * (γ + d * θ) + β * (γ + e * η) + f ^ 2 + h * f - (γ + β * η) * (γ + d * θ) -
        (γ * δ * (1 - θ) + d * α * θ + e * β * η * (1 - θ)) =
        β * (γ * (θ - η) - (d - e) * θ * η) := by
      simp only [α, β, γ, δ]; ring
    have hzero : β * (γ * (θ - η) - (d - e) * θ * η) = 0 := by rw [hθη_rel]; ring
    linarith only [hdiff, hzero]
  have hp_id : p = γ * δ * (1 - θ) + d * (d + h) * θ +
      (γ * e * (e + h) / (γ + (d - e) * θ)) * θ * (1 - θ) := by
    rw [hp_pre, hη_eq]
    simp only [α, β]
    ring
  -- Eq. (24): inequality chain p ≤ (1 - θ) * (1/4) + θ * τ * (τ + h).
  have hη_le_θ : η ≤ θ := by
    have hprod_nn : 0 ≤ (d - e) * θ * η :=
      mul_nonneg (mul_nonneg (by linarith only [hde]) hθ_nonneg) hη_nonneg
    have hsub : γ * θ - γ * η = γ * (θ - η) := by ring
    have h1 : γ * η ≤ γ * θ := by linarith only [hθη_rel, hprod_nn, hsub]
    exact le_of_mul_le_mul_left h1 hγ_pos
  have hγδ_le : γ * δ ≤ 1 / 4 := by
    have hsq : 0 ≤ (γ - δ) ^ 2 := sq_nonneg (γ - δ)
    have hid : 4 * (γ * δ) = (γ + δ) ^ 2 - (γ - δ) ^ 2 := by ring
    rw [hγδ_sum] at hid
    linarith only [hsq, hid]
  have hde_le : d * (d + h) + e * (e + h) ≤ (d + e) * (d + e + h) := by
    have hid : (d + e) * (d + e + h) - (d * (d + h) + e * (e + h)) = 2 * (d * e) := by ring
    have hde_nn : 0 ≤ d * e := mul_nonneg hd he
    linarith only [hid, hde_nn]
  have hde_τ : (d + e) * (d + e + h) ≤ τ * (τ + h) := by
    have h1 : d + e ≤ τ := by linarith only [hτ_eq, hf]
    have h2 : d + e + h ≤ τ + h := by linarith only [h1]
    exact mul_le_mul h1 h2 (by linarith only [hd, he, hh_pos]) (by linarith only [hd, he, hf, hτ_eq])
  have hp_bound : p ≤ (1 - θ) * (1 / 4) + θ * (τ * (τ + h)) := by
    have hlast : e * β * η * (1 - θ) ≤ e * β * θ := by
      have h1 : e * β * η * (1 - θ) ≤ e * β * θ * (1 - θ) := by
        have hcoeff : 0 ≤ e * β * (1 - θ) :=
          mul_nonneg (mul_nonneg he hβ_pos.le) (by linarith only [hθ_lt_one])
        calc e * β * η * (1 - θ) = (e * β * (1 - θ)) * η := by ring
          _ ≤ (e * β * (1 - θ)) * θ := mul_le_mul_of_nonneg_left hη_le_θ hcoeff
          _ = e * β * θ * (1 - θ) := by ring
      have h2 : e * β * θ * (1 - θ) ≤ e * β * θ := by
        have hcoeff : 0 ≤ e * β * θ := mul_nonneg (mul_nonneg he hβ_pos.le) hθ_nonneg
        have hle1 : 1 - θ ≤ 1 := by linarith only [hθ_nonneg]
        calc e * β * θ * (1 - θ) ≤ e * β * θ * 1 := mul_le_mul_of_nonneg_left hle1 hcoeff
          _ = e * β * θ := mul_one _
      linarith only [h1, h2]
    have hstep1 : p ≤ (1 - θ) * (γ * δ) + θ * (d * (d + h) + e * (e + h)) := by
      have hrhs : (1 - θ) * (γ * δ) + θ * (d * (d + h) + e * (e + h)) =
          γ * δ * (1 - θ) + d * (d + h) * θ + e * (e + h) * θ := by ring
      simp only [α, β] at hp_pre hlast
      linarith only [hp_pre, hlast, hrhs]
    have hstep2 : (1 - θ) * (γ * δ) ≤ (1 - θ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hγδ_le (by linarith only [hθ_lt_one])
    have hstep3 : θ * (d * (d + h) + e * (e + h)) ≤ θ * (τ * (τ + h)) :=
      mul_le_mul_of_nonneg_left (le_trans hde_le hde_τ) hθ_nonneg
    linarith only [hstep1, hstep2, hstep3]
  exact ⟨hθ_nonneg, hθ_lt_one, hp_id, hp_bound⟩

/-- Lemma 5.1 (`lem:H-bound`):
if `M = hSupportMatrix d e f z x0 x1 x2 x3 x4` (`d, e, f, z ≥ 0`, `x_i > 0`) has
spectrum `(1, μ, μ, ν, ν)` with `0 < μ < -ν < 1` and strictly positive unit Perron
vector `u`, then with `h = -(μ + ν)`, `p = -μ ν`, and `τ = 1 - 2 h`,
`p ≤ max (1/4) (τ * (τ + h))`. -/
theorem h_support_bound {d e f z x0 x1 x2 x3 x4 μ ν : ℝ} {u : Fin 5 → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hμ : 0 < μ) (hμν : μ < -ν) (hν : -ν < 1)
    (hSpec : HasRepeatedPairSpectrum (hSupportMatrix d e f z x0 x1 x2 x3 x4) 1 μ ν)
    (hu_pos : ∀ i : Fin 5, 0 < u i)
    (hu_unit : ∑ i : Fin 5, u i ^ 2 = 1)
    (hu_eig : (hSupportMatrix d e f z x0 x1 x2 x3 x4).mulVec u = (1 : ℝ) • u) :
    -(μ * ν) ≤ max (1 / 4 : ℝ) ((1 + 2 * μ + 2 * ν) * (1 + μ + ν)) := by
  have hτ_eq : (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν))) =
      (1 + 2 * μ + 2 * ν) * (1 + μ + ν) := by ring
  rw [← hτ_eq]
  by_cases hde : e ≤ d
  · obtain ⟨hθ0, hθ1, _, hp_le⟩ :=
      h_support_core_of_ge hd he hf hz hde hx0 hx1 hx2 hx3 hx4 hμ hμν hν hSpec
        hu_pos hu_unit hu_eig
    let B : ℝ := (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν)))
    let Mmax : ℝ := max (1 / 4 : ℝ) B
    let θ := z * u 3 / ((e + -(μ + ν)) * u 1)
    have h1 : (1 / 4 : ℝ) ≤ Mmax := le_max_left _ _
    have h2 : B ≤ Mmax := le_max_right _ _
    calc -(μ * ν) ≤ (1 - θ) * (1 / 4) + θ * B := hp_le
      _ ≤ (1 - θ) * Mmax + θ * Mmax :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hθ0)
      _ = Mmax := by ring
  · have hed : d ≤ e := le_of_not_ge hde
    let M := hSupportMatrix d e f z x0 x1 x2 x3 x4
    let M' := hSupportMatrix e d f z x3 x2 x1 x0 x4
    have hsim : IsPermSimilar M M' := ⟨reflectHPerm, (hSupportMatrix_reflect d e f z x0 x1 x2 x3 x4).symm⟩
    have hSpec' : HasRepeatedPairSpectrum M' 1 μ ν := hsim.hasRepeatedPairSpectrum hSpec
    let u' : Fin 5 → ℝ := fun i => u (reflectHPerm i)
    have hu'_pos : ∀ i : Fin 5, 0 < u' i := fun i => hu_pos (reflectHPerm i)
    have hu'_unit : ∑ i : Fin 5, u' i ^ 2 = 1 := by
      simpa only [u'] using (Equiv.sum_comp reflectHPerm (fun i => u i ^ 2)).trans hu_unit
    have hu'_eig : M'.mulVec u' = (1 : ℝ) • u' := by
      funext i
      have h := congrFun hu_eig (reflectHPerm i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at h ⊢
      change ∑ k : Fin 5, M' i k * u (reflectHPerm k) = u (reflectHPerm i)
      have hM' : ∀ k : Fin 5, M' i k = M (reflectHPerm i) (reflectHPerm k) := by
        intro k
        have heq := congrFun (congrFun (hSupportMatrix_reflect d e f z x0 x1 x2 x3 x4) i) k
        exact heq.symm
      simp_rw [hM']
      rw [← h]
      exact Equiv.sum_comp reflectHPerm (fun k => M (reflectHPerm i) k * u k)
    obtain ⟨hθ0, hθ1, _, hp_le⟩ :=
      h_support_core_of_ge he hd hf hz hed hx3 hx2 hx1 hx0 hx4 hμ hμν hν hSpec'
        hu'_pos hu'_unit hu'_eig
    let B : ℝ := (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν)))
    let Mmax : ℝ := max (1 / 4 : ℝ) B
    let θ := z * u' 3 / ((d + -(μ + ν)) * u' 1)
    have h1 : (1 / 4 : ℝ) ≤ Mmax := le_max_left _ _
    have h2 : B ≤ Mmax := le_max_right _ _
    calc -(μ * ν) ≤ (1 - θ) * (1 / 4) + θ * B := hp_le
      _ ≤ (1 - θ) * Mmax + θ * Mmax :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hθ0)
      _ = Mmax := by ring

/-- Strictness clause of Lemma 5.1 on the open curved arc (Theorem 7.2, lines 952–958):
when `-(μ * ν) = 1/4` and `1 + μ + 2 ν < 0` (so `τ < μ` and `τ(τ + h) < 1/4`),
the chord `z` must vanish, reducing the `H`-support to a weighted five-cycle. -/
theorem h_support_chord_zero_on_arc {d e f z x0 x1 x2 x3 x4 μ ν : ℝ} {u : Fin 5 → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hμ : 0 < μ) (hμν : μ < -ν) (hν : -ν < 1)
    (harc : -(μ * ν) = 1 / 4)
    (hline : 1 + μ + 2 * ν < 0)
    (hSpec : HasRepeatedPairSpectrum (hSupportMatrix d e f z x0 x1 x2 x3 x4) 1 μ ν)
    (hu_pos : ∀ i : Fin 5, 0 < u i)
    (hu_unit : ∑ i : Fin 5, u i ^ 2 = 1)
    (hu_eig : (hSupportMatrix d e f z x0 x1 x2 x3 x4).mulVec u = (1 : ℝ) • u) :
    z = 0 := by
  have hh_pos : 0 < -(μ + ν) := by linarith
  have hτ_nn : 0 ≤ 1 - 2 * (-(μ + ν)) := by
    have htr := trace_eq_of_repeated_pair (hSupportMatrix_isSymm d e f z x0 x1 x2 x3 x4) hSpec
    have htr_nn : 0 ≤ (hSupportMatrix d e f z x0 x1 x2 x3 x4).trace :=
      trace_nonneg_of_nonneg (hSupportMatrix_isSymmNonneg hd he hf hz
        hx0.le hx1.le hx2.le hx3.le hx4.le).2
    linarith
  have hτ_lt_μ : 1 - 2 * (-(μ + ν)) < μ := by linarith
  have hτ_lt_quarter : (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν))) < 1 / 4 := by
    have hμ_prod : μ * (μ + (-(μ + ν))) = -(μ * ν) := by ring
    nlinarith
  have hpos_gap :
      0 < 1 / 4 - (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν))) := by
    linarith
  by_cases hde : e ≤ d
  · obtain ⟨hθ0, _, _, hp_le⟩ :=
      h_support_core_of_ge hd he hf hz hde hx0 hx1 hx2 hx3 hx4 hμ hμν hν hSpec
        hu_pos hu_unit hu_eig
    let B : ℝ := (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν)))
    let θ : ℝ := z * u 3 / ((e + -(μ + ν)) * u 1)
    have hθ_zero : θ = 0 := by
      have hre : (1 - θ) * (1 / 4) + θ * B = 1 / 4 - θ * (1 / 4 - B) := by ring
      have hmul : θ * (1 / 4 - B) ≤ 0 := by linarith [harc, hp_le, hre]
      have hθ_le : θ ≤ 0 := by
        by_contra hgt
        have hpos : 0 < θ * (1 / 4 - B) := mul_pos (lt_of_not_ge hgt) hpos_gap
        linarith
      exact le_antisymm hθ_le hθ0
    have hden_pos : 0 < (e + -(μ + ν)) * u 1 := mul_pos (by linarith) (hu_pos 1)
    have hnum_zero : z * u 3 = 0 := (div_eq_zero_iff.mp hθ_zero).resolve_right hden_pos.ne'
    exact (mul_eq_zero.mp hnum_zero).resolve_right (hu_pos 3).ne'
  · have hed : d ≤ e := le_of_not_ge hde
    let M := hSupportMatrix d e f z x0 x1 x2 x3 x4
    let M' := hSupportMatrix e d f z x3 x2 x1 x0 x4
    have hsim : IsPermSimilar M M' := ⟨reflectHPerm, (hSupportMatrix_reflect d e f z x0 x1 x2 x3 x4).symm⟩
    have hSpec' : HasRepeatedPairSpectrum M' 1 μ ν := hsim.hasRepeatedPairSpectrum hSpec
    let u' : Fin 5 → ℝ := fun i => u (reflectHPerm i)
    have hu'_pos : ∀ i : Fin 5, 0 < u' i := fun i => hu_pos (reflectHPerm i)
    have hu'_unit : ∑ i : Fin 5, u' i ^ 2 = 1 := by
      simpa only [u'] using (Equiv.sum_comp reflectHPerm (fun i => u i ^ 2)).trans hu_unit
    have hu'_eig : M'.mulVec u' = (1 : ℝ) • u' := by
      funext i
      have h := congrFun hu_eig (reflectHPerm i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at h ⊢
      change ∑ k : Fin 5, M' i k * u (reflectHPerm k) = u (reflectHPerm i)
      have hM' : ∀ k : Fin 5, M' i k = M (reflectHPerm i) (reflectHPerm k) := by
        intro k
        have heq := congrFun (congrFun (hSupportMatrix_reflect d e f z x0 x1 x2 x3 x4) i) k
        exact heq.symm
      simp_rw [hM']
      rw [← h]
      exact Equiv.sum_comp reflectHPerm (fun k => M (reflectHPerm i) k * u k)
    obtain ⟨hθ0, _, _, hp_le⟩ :=
      h_support_core_of_ge he hd hf hz hed hx3 hx2 hx1 hx0 hx4 hμ hμν hν hSpec'
        hu'_pos hu'_unit hu'_eig
    let B : ℝ := (1 - 2 * (-(μ + ν))) * ((1 - 2 * (-(μ + ν))) + (-(μ + ν)))
    let θ : ℝ := z * u' 3 / ((d + -(μ + ν)) * u' 1)
    have hθ_zero : θ = 0 := by
      have hre : (1 - θ) * (1 / 4) + θ * B = 1 / 4 - θ * (1 / 4 - B) := by ring
      have hmul : θ * (1 / 4 - B) ≤ 0 := by linarith [harc, hp_le, hre]
      have hθ_le : θ ≤ 0 := by
        by_contra hgt
        have hpos : 0 < θ * (1 / 4 - B) := mul_pos (lt_of_not_ge hgt) hpos_gap
        linarith
      exact le_antisymm hθ_le hθ0
    have hden_pos : 0 < (d + -(μ + ν)) * u' 1 := mul_pos (by linarith) (hu'_pos 1)
    have hnum_zero : z * u' 3 = 0 := (div_eq_zero_iff.mp hθ_zero).resolve_right hden_pos.ne'
    exact (mul_eq_zero.mp hnum_zero).resolve_right (hu'_pos 3).ne'

/-- Completion of the two support obstructions in Theorem 1.1 (Section 5, lines 655–667):
in the strict failure domain `0 < a < t < l ≤ 1`, `4 a t > 1`, `1 + a - 2 t < 0`:
1. No weighted five-cycle with positive unit Perron vector realizes `(l, a, a, -t, -t)`;
2. No normalized `H`-support matrix (`μ = a / l`, `ν = -t / l`) with positive unit Perron
   vector realizes `(1, μ, μ, ν, ν)`. -/
theorem no_cycle_or_h_support_in_excluded_region {l a t : ℝ}
    (ha : 0 < a) (hat : a < t) (htl : t < l) (hl1 : l ≤ 1)
    (h4at : 1 < 4 * a * t) (hline : 1 + a - 2 * t < 0) :
    (∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (v : Fin 5 → ℝ),
      IsWeightedFiveCycle A →
      HasRepeatedPairSpectrum A l a (-t) →
      (∀ i, 0 < v i) → (∑ i, v i ^ 2 = 1) → A.mulVec v = l • v → False) ∧
    (∀ (d e f z x0 x1 x2 x3 x4 : ℝ) (u : Fin 5 → ℝ),
      0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ z →
      0 < x0 → 0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 →
      HasRepeatedPairSpectrum (hSupportMatrix d e f z x0 x1 x2 x3 x4) 1 (a / l) (-t / l) →
      (∀ i, 0 < u i) → (∑ i, u i ^ 2 = 1) →
      (hSupportMatrix d e f z x0 x1 x2 x3 x4).mulVec u = (1 : ℝ) • u → False) := by
  have hl_pos : 0 < l := by linarith
  refine ⟨?_, ?_⟩
  · intro A v hC hSpec hv_pos hv_unit hv_eig
    have hbd := weighted_cycle_bound hC hSpec htl hat ha hv_pos hv_unit hv_eig
    have hl_sq : l ^ 2 ≤ 1 := by nlinarith
    linarith
  · intro d e f z x0 x1 x2 x3 x4 u hd he hf hz hx0 hx1 hx2 hx3 hx4 hSpec hu_pos hu_unit hu_eig
    let μ : ℝ := a / l
    let ν : ℝ := -t / l
    have hμ : 0 < μ := div_pos ha hl_pos
    have hμν : μ < -ν := by
      have hneg : -ν = t / l := by simp only [ν]; ring
      rw [hneg]
      exact div_lt_div_of_pos_right hat hl_pos
    have hν : -ν < 1 := by
      have hneg : -ν = t / l := by simp only [ν]; ring
      rw [hneg]
      exact (div_lt_one hl_pos).mpr htl
    have hbd := h_support_bound hd he hf hz hx0 hx1 hx2 hx3 hx4 hμ hμν hν hSpec
      hu_pos hu_unit hu_eig
    have htr_nn : 0 ≤ 1 + 2 * μ + 2 * ν := by
      have htr := trace_eq_of_repeated_pair (hSupportMatrix_isSymm d e f z x0 x1 x2 x3 x4) hSpec
      have hnn := trace_nonneg_of_nonneg (hSupportMatrix_isSymmNonneg hd he hf hz
        hx0.le hx1.le hx2.le hx3.le hx4.le).2
      linarith
    have h1_lt : (1 / 4 : ℝ) < -(μ * ν) := by
      have hprod : -(μ * ν) = a * t / l ^ 2 := by simp only [μ, ν]; ring
      rw [hprod]
      have hl_sq_pos : 0 < l ^ 2 := sq_pos_of_pos hl_pos
      have hl_sq_le : l ^ 2 ≤ 1 := by nlinarith
      rw [lt_div_iff₀ hl_sq_pos]
      nlinarith
    have h2_lt : (1 + 2 * μ + 2 * ν) * (1 + μ + ν) < -(μ * ν) := by
      have hτ_lt_μ : 1 + 2 * μ + 2 * ν < μ := by
        have hdiff : (1 + 2 * μ + 2 * ν) - μ = (l + a - 2 * t) / l := by
          simp only [μ, ν]; field_simp [hl_pos.ne']; ring
        have hnum : l + a - 2 * t < 0 := by linarith
        have hdiv : (l + a - 2 * t) / l < 0 := div_neg_of_neg_of_pos hnum hl_pos
        linarith
      have hh_pos : 0 < -(μ + ν) := by linarith
      have hμ_prod : μ * (μ - (μ + ν)) = -(μ * ν) := by ring
      have hτ_prod : (1 + 2 * μ + 2 * ν) * ((1 + 2 * μ + 2 * ν) - (μ + ν)) =
          (1 + 2 * μ + 2 * ν) * (1 + μ + ν) := by ring
      nlinarith
    have hmax_lt : max (1 / 4 : ℝ) ((1 + 2 * μ + 2 * ν) * (1 + μ + ν)) < -(μ * ν) :=
      max_lt h1_lt h2_lt
    linarith

end SniepRepeatedPair
