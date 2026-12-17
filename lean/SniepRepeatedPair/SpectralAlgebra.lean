/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / repository terms.
Authors: Samuil Petkov
-/
import SniepRepeatedPair.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Power Traces and Quadratic Rank-One Identity

This file connects the characteristic polynomial `(X - l)(X - a)^2(X - b)^2` of a
real symmetric `5 × 5` matrix to:
1. All power traces `tr(A^k) = l^k + 2 a^k + 2 b^k` (using the spectral theorem
   `Matrix.IsHermitian.spectral_theorem` and `Matrix.IsHermitian.charpoly_eq`);
2. Unconditional necessity of `S = 1 + 2a + 2b ≥ 0` for all realizations (Theorem 1.1
   trace condition);
3. Impossibility of trace zero in the strict failure domain (Section 2, Lemma 2.1);
4. The quadratic rank-one identity `A^2 - (a + b) A + ab I = (l - a)(l - b) v vᵀ`
   (eqs. (10) and (14) of `paper/main.tex`), proved via Cayley–Hamilton and the
   Frobenius-norm vanishing of a symmetric matrix with zero squared trace.
-/

namespace SniepRepeatedPair

open scoped Matrix

private theorem roots_mul_X_sub_C (p : Polynomial ℝ) (r : ℝ) (hp : p ≠ 0) :
    (p * (Polynomial.X - Polynomial.C r)).roots = p.roots + {r} := by
  rw [Polynomial.roots_mul (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero r)),
    Polynomial.roots_X_sub_C]

/-- For every real symmetric `5 × 5` matrix `A` with repeated-pair spectrum `(l, a, a, b, b)`
and every `k : ℕ`, the power trace satisfies `tr(A^k) = l^k + 2 a^k + 2 b^k`. -/
theorem trace_pow_eq_of_repeated_pair {A : Matrix (Fin 5) (Fin 5) ℝ} {l a b : ℝ}
    (hSymm : A.IsSymm) (hSpec : HasRepeatedPairSpectrum A l a b) (k : ℕ) :
    (A ^ k).trace = l ^ k + 2 * a ^ k + 2 * b ^ k := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have htr_eig : (A ^ k).trace = ∑ i : Fin 5, (hH.eigenvalues i) ^ k := by
    have hspec := hH.spectral_theorem
    let U := hH.eigenvectorUnitary
    let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hpow : A ^ k = (Unitary.conjStarAlgAut ℝ (Matrix (Fin 5) (Fin 5) ℝ) U) (D ^ k) := by
      rw [hspec, map_pow]
    rw [hpow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm ((U : Matrix (Fin 5) (Fin 5) ℝ) * D ^ k)
        (star (U : Matrix (Fin 5) (Fin 5) ℝ)),
      ← Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.one_mul]
    change (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) ^ k).trace = _
    rw [Matrix.diagonal_pow]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ite_true,
      Pi.pow_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hcp : A.charpoly = ∏ i : Fin 5, (Polynomial.X - Polynomial.C (hH.eigenvalues i)) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.charpoly_eq
  have hpoly :
      (∏ i : Fin 5, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) =
      (Polynomial.X - Polynomial.C l) *
      (Polynomial.X - Polynomial.C a) ^ 2 *
      (Polynomial.X - Polynomial.C b) ^ 2 :=
    hcp.symm.trans hSpec
  have hroots :
      (∏ i : Fin 5, (Polynomial.X - Polynomial.C (hH.eigenvalues i))).roots =
      ((Polynomial.X - Polynomial.C l) *
        (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2).roots :=
    congrArg Polynomial.roots hpoly
  have hlhs :
      (∏ i : Fin 5, (Polynomial.X - Polynomial.C (hH.eigenvalues i))).roots =
      ({hH.eigenvalues 0} : Multiset ℝ) + {hH.eigenvalues 1} + {hH.eigenvalues 2} +
        {hH.eigenvalues 3} + {hH.eigenvalues 4} := by
    rw [Fin.prod_univ_five]
    have h0 : Polynomial.X - Polynomial.C (hH.eigenvalues 0) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have h1 : Polynomial.X - Polynomial.C (hH.eigenvalues 1) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have h2 : Polynomial.X - Polynomial.C (hH.eigenvalues 2) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have h3 : Polynomial.X - Polynomial.C (hH.eigenvalues 3) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    rw [roots_mul_X_sub_C _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3),
      roots_mul_X_sub_C _ _ (mul_ne_zero (mul_ne_zero h0 h1) h2),
      roots_mul_X_sub_C _ _ (mul_ne_zero h0 h1),
      roots_mul_X_sub_C _ _ h0,
      Polynomial.roots_X_sub_C]
  have hrhs :
      ((Polynomial.X - Polynomial.C l) *
        (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2).roots =
      ({l} : Multiset ℝ) + ({a} + {a}) + ({b} + {b}) := by
    have hl0 : Polynomial.X - Polynomial.C l ≠ 0 := Polynomial.X_sub_C_ne_zero l
    have ha0 : (Polynomial.X - Polynomial.C a) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a)
    have hb0 : (Polynomial.X - Polynomial.C b) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero b)
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hl0 ha0) hb0),
      Polynomial.roots_mul (mul_ne_zero hl0 ha0),
      Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      two_nsmul, two_nsmul]
  rw [hlhs, hrhs] at hroots
  have hsum := congrArg (fun m : Multiset ℝ => (m.map (fun x => x ^ k)).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton] at hsum
  rw [htr_eig, Fin.sum_univ_five]
  linarith

/-- Trace of a real symmetric `5 × 5` matrix with spectrum `(l, a, a, b, b)`. -/
theorem trace_eq_of_repeated_pair {A : Matrix (Fin 5) (Fin 5) ℝ} {l a b : ℝ}
    (hSymm : A.IsSymm) (hSpec : HasRepeatedPairSpectrum A l a b) :
    A.trace = l + 2 * a + 2 * b := by
  simpa only [pow_one] using trace_pow_eq_of_repeated_pair hSymm hSpec 1

/-- Unconditional necessity of the trace condition `S = 1 + 2a + 2b ≥ 0` (Theorem 1.1). -/
theorem trace_nonneg_of_isRealizable {a b : ℝ} (h : IsRealizable a b) :
    0 ≤ traceS a b := by
  rcases h with ⟨A, hSN, hSpec⟩
  have htr : A.trace = traceS a b := trace_eq_of_repeated_pair hSN.1 hSpec
  rw [← htr]
  exact trace_nonneg_of_nonneg hSN.2

/-- Section 2 (Lemma 2.1): in the strict domain `a < t`, `l ≤ 1`, `4at > 1`, no real
symmetric entrywise nonnegative matrix with spectrum `(l, a, a, -t, -t)` has trace zero. -/
theorem trace_zero_impossible_in_strict_domain {A : Matrix (Fin 5) (Fin 5) ℝ} {l a t : ℝ}
    (hSN : IsSymmNonneg A) (hSpec : HasRepeatedPairSpectrum A l a (-t))
    (hl1 : l ≤ 1) (hat : a < t) (h4at : 1 < 4 * a * t)
    (hT : l + 2 * a - 2 * t = 0) : False := by
  have h3_nonneg : 0 ≤ (A ^ 3).trace := trace_pow_nonneg_of_nonneg hSN.2 3
  have h3_eq : (A ^ 3).trace = l ^ 3 + 2 * a ^ 3 - 2 * t ^ 3 := by
    have h := trace_pow_eq_of_repeated_pair hSN.1 hSpec 3
    linarith [show (-t) ^ 3 = -(t ^ 3) by ring]
  have h3_neg : l ^ 3 + 2 * a ^ 3 - 2 * t ^ 3 < 0 :=
    trace_cube_neg_of_trace_zero hl1 hat h4at hT
  linarith

/-- A real symmetric `5 × 5` matrix whose square has trace zero is the zero matrix. -/
theorem eq_zero_of_isSymm_of_trace_mul_self_eq_zero {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hSymm : M.IsSymm) (htr : (M * M).trace = 0) : M = 0 := by
  have hsum : ∑ i : Fin 5, ∑ k : Fin 5, (M i k) ^ 2 = 0 := by
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have hki : M k i = M i k := Matrix.IsSymm.ext_iff.mp hSymm i k
    rw [hki, sq]
  ext i j
  have hrow_nonneg : ∀ r : Fin 5, 0 ≤ ∑ k : Fin 5, (M r k) ^ 2 :=
    fun r => Finset.sum_nonneg fun k _ => sq_nonneg (M r k)
  have hrow_le : ∑ k : Fin 5, (M i k) ^ 2 ≤ ∑ r : Fin 5, ∑ k : Fin 5, (M r k) ^ 2 :=
    Finset.single_le_sum (fun r _ => hrow_nonneg r) (Finset.mem_univ i)
  have hrow_zero : ∑ k : Fin 5, (M i k) ^ 2 = 0 :=
    le_antisymm (by linarith) (hrow_nonneg i)
  have hsq_le : (M i j) ^ 2 ≤ ∑ k : Fin 5, (M i k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ j)
  have hsq_zero : (M i j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq_zero

private theorem sub_smul_one_comm (A : Matrix (Fin 5) (Fin 5) ℝ) (r s : ℝ) :
    (A - r • (1 : Matrix (Fin 5) (Fin 5) ℝ)) * (A - s • 1) =
    (A - s • 1) * (A - r • 1) := by
  simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem isSymm_sub_smul_one {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hSymm : A.IsSymm) (r : ℝ) :
    (A - r • (1 : Matrix (Fin 5) (Fin 5) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    hSymm.eq]

/-- Fundamental quadratic rank-one identity (eqs. (10) and (14) of `paper/main.tex`):
for any real symmetric `5 × 5` matrix `A` with spectrum `(l, a, a, b, b)` and unit
`l`-eigenvector `v`,
`A^2 - (a + b) • A + (a * b) • 1 = ((l - a) * (l - b)) • vecMulVec v v`. -/
theorem quadratic_spectral_identity {A : Matrix (Fin 5) (Fin 5) ℝ} {l a b : ℝ}
    {v : Fin 5 → ℝ}
    (hSymm : A.IsSymm)
    (hSpec : HasRepeatedPairSpectrum A l a b)
    (hv_eig : A.mulVec v = l • v)
    (hv_unit : ∑ i : Fin 5, v i ^ 2 = 1) :
    A ^ 2 - (a + b) • A + (a * b) • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
      ((l - a) * (l - b)) • Matrix.vecMulVec v v := by
  let I : Matrix (Fin 5) (Fin 5) ℝ := 1
  let Al := A - l • I
  let Aa := A - a • I
  let Ab := A - b • I
  -- Step 1: Cayley–Hamilton gives Al * Aa^2 * Ab^2 = 0.
  have hCH : Al * Aa ^ 2 * Ab ^ 2 = 0 := by
    have h0 := Matrix.aeval_self_charpoly A
    rw [hSpec] at h0
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h0
    exact h0
  -- Step 2: W = Al * Aa * Ab is symmetric and W * W = 0, so W = 0.
  let W : Matrix (Fin 5) (Fin 5) ℝ := Al * Aa * Ab
  have hW_symm : W.IsSymm := by
    have hAl : Alᵀ = Al := (isSymm_sub_smul_one hSymm l).eq
    have hAa : Aaᵀ = Aa := (isSymm_sub_smul_one hSymm a).eq
    have hAb : Abᵀ = Ab := (isSymm_sub_smul_one hSymm b).eq
    rw [Matrix.IsSymm]
    calc Wᵀ = Abᵀ * (Al * Aa)ᵀ := Matrix.transpose_mul (Al * Aa) Ab
      _ = Abᵀ * (Aaᵀ * Alᵀ) := by rw [Matrix.transpose_mul]
      _ = Ab * (Aa * Al) := by rw [hAb, hAa, hAl]
      _ = Ab * (Al * Aa) := by rw [sub_smul_one_comm A a l]
      _ = (Ab * Al) * Aa := by rw [Matrix.mul_assoc]
      _ = (Al * Ab) * Aa := by rw [sub_smul_one_comm A b l]
      _ = Al * (Ab * Aa) := by rw [Matrix.mul_assoc]
      _ = Al * (Aa * Ab) := by rw [sub_smul_one_comm A b a]
      _ = W := by rw [← Matrix.mul_assoc]
  have hW2 : W * W = 0 := by
    have hcomm1 : Ab * Al = Al * Ab := sub_smul_one_comm A b l
    have hcomm2 : Ab * Aa = Aa * Ab := sub_smul_one_comm A b a
    have hcomm3 : Aa * Al = Al * Aa := sub_smul_one_comm A a l
    calc W * W
        = Al * Aa * (Ab * Al) * Aa * Ab := by simp only [W, Matrix.mul_assoc]
      _ = Al * Aa * (Al * Ab) * Aa * Ab := by rw [hcomm1]
      _ = Al * (Aa * Al) * (Ab * Aa) * Ab := by simp only [Matrix.mul_assoc]
      _ = Al * (Al * Aa) * (Aa * Ab) * Ab := by rw [hcomm3, hcomm2]
      _ = Al * (Al * Aa ^ 2 * Ab ^ 2) := by
            simp only [sq, Matrix.mul_assoc]
      _ = Al * 0 := by rw [hCH]
      _ = 0 := Matrix.mul_zero Al
  have hW0 : W = 0 :=
    eq_zero_of_isSymm_of_trace_mul_self_eq_zero hW_symm (by
      rw [hW2]
      simp only [Matrix.trace, Matrix.diag, Matrix.zero_apply, Finset.sum_const_zero])
  -- Step 3: Define E = Aa * Ab - c • v vᵀ.
  let c : ℝ := (l - a) * (l - b)
  let V : Matrix (Fin 5) (Fin 5) ℝ := Matrix.vecMulVec v v
  let E : Matrix (Fin 5) (Fin 5) ℝ := Aa * Ab - c • V
  have hAaAb_eq : Aa * Ab = A ^ 2 - (a + b) • A + (a * b) • I := by
    simp only [Aa, Ab, I, sub_mul, mul_sub, sq, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE_expand : E = A ^ 2 - (a + b) • A + (a * b) • I - c • V := by
    simp only [E, hAaAb_eq]
  have hV_symm : V.IsSymm := by
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    exact mul_comm (v j) (v i)
  have hE_symm : E.IsSymm := by
    have hAaAb : (Aa * Ab).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, (isSymm_sub_smul_one hSymm b).eq,
        (isSymm_sub_smul_one hSymm a).eq, sub_smul_one_comm A b a]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hAaAb.eq, hV_symm.eq]
  -- Step 4: A * V = l • V, so Al * V = 0, hence Al * E = W = 0 and A * E = l • E.
  have hAV : A * V = l • V := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hi : ∑ k : Fin 5, A i k * v k = l * v i := by
      have h := congrFun hv_eig i
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
    calc ∑ k : Fin 5, A i k * (v k * v j)
        = (∑ k : Fin 5, A i k * v k) * v j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (l * v i) * v j := by rw [hi]
      _ = l * (v i * v j) := by ring
  have hAlV : Al * V = 0 := by
    simp only [Al, I, sub_mul, hAV, smul_mul_assoc, Matrix.one_mul, sub_self]
  have hAlE : Al * E = 0 := by
    calc Al * E = Al * (Aa * Ab) - c • (Al * V) := by
          simp only [E, mul_sub, mul_smul_comm]
      _ = W - c • 0 := by rw [← Matrix.mul_assoc, hAlV]
      _ = 0 := by rw [hW0, smul_zero, sub_zero]
  have hAE : A * E = l • E := by
    have h : A * E - l • E = 0 := by
      simpa only [Al, I, sub_mul, smul_mul_assoc, Matrix.one_mul] using hAlE
    exact sub_eq_zero.mp h
  -- Step 5: V * E = 0 because E * v = 0 and E is symmetric.
  have hVE : V * E = 0 := by
    have hEv : ∀ j : Fin 5, ∑ k : Fin 5, v k * E k j = 0 := by
      intro j
      have hAvj : ∑ k : Fin 5, A j k * v k = l * v j := by
        have h := congrFun hv_eig j
        simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
      have hA2vj : ∑ k : Fin 5, (A ^ 2) j k * v k = l ^ 2 * v j := by
        simp only [sq, Matrix.mul_apply]
        calc ∑ k : Fin 5, (∑ r : Fin 5, A j r * A r k) * v k
            = ∑ r : Fin 5, A j r * (∑ k : Fin 5, A r k * v k) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = ∑ r : Fin 5, A j r * (l * v r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hr := congrFun hv_eig r
              have hr' : ∑ k : Fin 5, A r k * v k = l * v r := by
                simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hr
              rw [hr']
          _ = l * ∑ r : Fin 5, A j r * v r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = l * (l * v j) := by rw [hAvj]
          _ = l * l * v j := by ring
      have hIvj : ∑ k : Fin 5, I j k * v k = v j := by
        rw [Finset.sum_eq_single j]
        · simp only [I, Matrix.one_apply, ite_true, one_mul]
        · intro k _ hk
          simp only [I, Matrix.one_apply, if_neg (Ne.symm hk), zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hVvj : ∑ k : Fin 5, V j k * v k = v j := by
        calc ∑ k : Fin 5, (v j * v k) * v k
            = v j * ∑ k : Fin 5, v k ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = v j * 1 := by rw [hv_unit]
          _ = v j := mul_one _
      calc ∑ k : Fin 5, v k * E k j
          = ∑ k : Fin 5, E j k * v k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.IsSymm.ext_iff.mp hE_symm j k, mul_comm]
        _ = ∑ k : Fin 5, ((A ^ 2) j k - (a + b) * A j k + (a * b) * I j k - c * V j k) * v k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hE_expand]
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        _ = (∑ k : Fin 5, (A ^ 2) j k * v k)
            - (a + b) * (∑ k : Fin 5, A j k * v k)
            + (a * b) * (∑ k : Fin 5, I j k * v k)
            - c * (∑ k : Fin 5, V j k * v k) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = l ^ 2 * v j - (a + b) * (l * v j) + (a * b) * v j - c * v j := by
            rw [hA2vj, hAvj, hIvj, hVvj]
        _ = 0 := by simp only [c]; ring
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ k : Fin 5, v i * v k * E k j
        = v i * ∑ k : Fin 5, v k * E k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * 0 := by rw [hEv j]
      _ = 0 := mul_zero _
  -- Step 6: E * E = c • E.
  have hE2 : E * E = c • E := by
    have hAbE : Ab * E = (l - b) • E := by
      simp only [Ab, I, sub_mul, hAE, smul_mul_assoc, Matrix.one_mul, sub_smul]
    have hAaAbE : Aa * (Ab * E) = c • E := by
      rw [hAbE, mul_smul_comm]
      have hAaE : Aa * E = (l - a) • E := by
        simp only [Aa, I, sub_mul, hAE, smul_mul_assoc, Matrix.one_mul, sub_smul]
      rw [hAaE, smul_smul, mul_comm (l - b) (l - a)]
    calc E * E = (Aa * Ab) * E - c • (V * E) := by
          simp only [E, sub_mul, smul_mul_assoc]
      _ = Aa * (Ab * E) - c • 0 := by rw [Matrix.mul_assoc, hVE]
      _ = c • E := by rw [hAaAbE, smul_zero, sub_zero]
  -- Step 7: tr(E) = 0, so tr(E * E) = c * tr(E) = 0, hence E = 0.
  have hE_trace : E.trace = 0 := by
    have htr1 : A.trace = l + 2 * a + 2 * b := trace_eq_of_repeated_pair hSymm hSpec
    have htr2 : (A ^ 2).trace = l ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 :=
      trace_pow_eq_of_repeated_pair hSymm hSpec 2
    have htrI : I.trace = 5 := by
      simp only [I, Matrix.trace, Matrix.diag, Matrix.one_apply, ite_true,
        Fin.sum_univ_five]
      ring
    have htrV : V.trace = 1 := by
      simp only [V, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
      rw [← hv_unit]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hE_expand, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      htr2, htr1, htrI, htrV]
    simp only [c]
    ring
  have hE0 : E = 0 :=
    eq_zero_of_isSymm_of_trace_mul_self_eq_zero hE_symm
      (by rw [hE2, Matrix.trace_smul, smul_eq_mul, hE_trace, mul_zero])
  have hE_eq : A ^ 2 - (a + b) • A + (a * b) • I - c • V = 0 := by
    rw [← hE_expand, hE0]
  exact sub_eq_zero.mp hE_eq

end SniepRepeatedPair
