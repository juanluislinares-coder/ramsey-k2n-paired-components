import TrazaBloque
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Arithmetic constraints on a support block of nonzero trace -/

namespace Pares
open Matrix Finset
variable {I : Type} [Fintype I]

/-- A rational eigenvalue of an integer matrix is integral.
Use the gcd of the entries, so neither numerator nor denominator has to be reduced. -/
theorem eigenDivides (B : Matrix I I ℤ) {v : I → ℤ} (hv : v ≠ 0)
    {p q : ℤ} (e : p • (B *ᵥ v) = q • v) : p ∣ q := by
  have g : univ.gcd v ≠ 0 := by
    intro h
    exact hv (funext fun i => gcd_eq_zero_iff.mp h i (mem_univ _))
  have d : univ.gcd v ∣ univ.gcd (B *ᵥ v) := by
    apply Finset.dvd_gcd
    intro i _
    exact dvd_sum fun j _ => dvd_mul_of_dvd_right (Finset.gcd_dvd (mem_univ j)) _
  have r := congrArg (fun x : I → ℤ => univ.gcd x) e
  change (univ.gcd fun i => p * (B *ᵥ v) i) = (univ.gcd fun i => q * v i) at r
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left] at r
  have t : normalize p * univ.gcd v ∣ normalize q * univ.gcd v := by
    rw [← r]
    exact mul_dvd_mul_left _ d
  rwa [mul_dvd_mul_iff_right g, normalize_dvd_iff, dvd_normalize_iff] at t

variable [DecidableEq I] {A U : Matrix I I ℤ} {p α s : ℤ}

/-- On the kernel of AU − αI, both AU and UA act by α.
Thus pU² acts by α² there. -/
theorem blockDvdSq (sq : A * A = p • (1 : Matrix I I ℤ))
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ))
    (ha : A.trace ≠ 0) : p ∣ α ^ 2 := by
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr (antiSingular ha (blockAnti h))
  rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec, ← mulVec_mulVec] at e
  have f := congrArg (fun B => B *ᵥ v) h
  change (A * U + U * A) *ᵥ v = ((2 * α) • (1 : Matrix I I ℤ)) *ᵥ v at f
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, smul_mulVec,
    one_mulVec, two_mul, add_smul, add_right_inj] at f
  apply eigenDivides (U * U) hv
  calc
    p • ((U * U) *ᵥ v) = U *ᵥ (A *ᵥ (A *ᵥ (U *ᵥ v))) := by
      rw [mulVec_mulVec (U *ᵥ v) A A, sq, smul_mulVec, one_mulVec, mulVec_smul,
        mulVec_mulVec]
    _ = α ^ 2 • v := by
      rw [e, mulVec_smul, mulVec_smul, f, smul_smul, pow_two]

theorem blockDivisibility (sq : A * A = s ^ 2 • (1 : Matrix I I ℤ))
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ))
    (ha : A.trace ≠ 0) : s ∣ α :=
  (Int.pow_dvd_pow_iff two_ne_zero).mp (blockDvdSq sq h ha)

/-- The sum of a multiset of signed copies of r is the signed count times r. -/
private theorem signedCount {K : Type} [Field K] (r : K) (L : Multiset K)
    (h : ∀ x ∈ L, x = r ∨ x = -r) :
    ∃ k : ℤ, L.sum = (k : K) * r ∧ k % 2 = (L.card : ℤ) % 2 ∧
      -(L.card : ℤ) ≤ k ∧ k ≤ (L.card : ℤ) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons x L ih =>
    obtain ⟨k, hk, hp, hl, hu⟩ := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    rw [Multiset.sum_cons, hk, Multiset.card_cons]
    rcases h x (Multiset.mem_cons_self _ _) with rfl|hx
    · exact ⟨1 + k, by rw [Int.cast_add, Int.cast_one, add_mul, one_mul], by omega⟩
    · exact ⟨-1 + k, by rw [hx, Int.cast_add, Int.cast_neg, Int.cast_one, add_mul, neg_one_mul],
        by omega⟩

/-- Computing the trace over a splitting field accounts for the precise parity
and range of the difference between the two eigenvalue multiplicities. -/
private theorem traceOverClosure {K : Type} [Field K] [IsAlgClosed K]
    (B : Matrix I I K) (r : K) (sq : B * B = r ^ 2 • (1 : Matrix I I K)) :
    ∃ k : ℤ, B.trace = (k : K) * r ∧ k % 2 = (Fintype.card I : ℤ) % 2 ∧
      -(Fintype.card I : ℤ) ≤ k ∧ k ≤ (Fintype.card I : ℤ) := by
  have roots : ∀ x ∈ B.charpoly.roots, x = r ∨ x = -r := by
    intro x hx
    have d : B.charpoly.eval x = 0 := Polynomial.isRoot_of_mem_roots hx
    rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at d
    have e : (x • (1 : Matrix I I K) - B) * (x • (1 : Matrix I I K) + B) =
        (x^2 - r^2) • (1 : Matrix I I K) := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sq,
        smul_smul, pow_two x, sub_smul]
      abel
    have p := congrArg Matrix.det e
    simp only [det_mul, d, zero_mul, det_smul, det_one, mul_one] at p
    exact eq_or_eq_neg_of_sq_eq_sq x r (sub_eq_zero.mp (eq_zero_of_pow_eq_zero p.symm))
  have z := signedCount r B.charpoly.roots roots
  rwa [← trace_eq_sum_roots_charpoly, IsAlgClosed.card_roots_eq_natDegree,
    charpoly_natDegree_eq_dim] at z

private theorem blockMultiplicityAux (sq : A * A = p • (1 : Matrix I I ℤ))
    {r : AlgebraicClosure ℚ} (hr : r ^ 2 = (p : AlgebraicClosure ℚ)) :
    ∃ k : ℤ, (A.trace : AlgebraicClosure ℚ) = (k : AlgebraicClosure ℚ) * r ∧
      k % 2 = (Fintype.card I : ℤ) % 2 ∧
      -(Fintype.card I : ℤ) ≤ k ∧ k ≤ (Fintype.card I : ℤ) := by
  let B : Matrix I I (AlgebraicClosure ℚ) := (Int.castRingHom _).mapMatrix A
  have b : B * B = r ^ 2 • (1 : Matrix I I (AlgebraicClosure ℚ)) := by
    unfold B
    rw [← map_mul, sq, map_zsmul, map_one, hr, Int.cast_smul_eq_zsmul]
  have t : B.trace = (A.trace : AlgebraicClosure ℚ) := by
    simp [B, trace, RingHom.mapMatrix_apply]
  rw [← t]
  exact traceOverClosure B r b

/-- The trace of a square root of pI is k√p, with k the signed multiplicity. -/
theorem blockMultiplicity (sq : A * A = s ^ 2 • (1 : Matrix I I ℤ)) :
    ∃ k : ℤ, A.trace = k * s ∧ k % 2 = (Fintype.card I : ℤ) % 2 ∧
      -(Fintype.card I : ℤ) ≤ k ∧ k ≤ (Fintype.card I : ℤ) := by
  obtain ⟨k, hk, h⟩ := blockMultiplicityAux sq (Int.cast_pow (R := AlgebraicClosure ℚ) s 2).symm
  exact ⟨k, Int.cast_injective (α := AlgebraicClosure ℚ) (by rw [Int.cast_mul, hk]), h⟩

/-- With nonzero trace the eigenvalue modulus is necessarily an integer. -/
theorem blockSquare (sq : A * A = p • (1 : Matrix I I ℤ)) (ha : A.trace ≠ 0) :
    ∃ s : ℤ, p = s ^ 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgebraicClosure ℚ) (show 0 < 2 by decide)
  obtain ⟨k, hk, _⟩ := blockMultiplicityAux sq hr
  have e : A.trace ^ 2 = k ^ 2 * p := by
    apply Int.cast_injective (α := AlgebraicClosure ℚ)
    rw [Int.cast_pow, hk, mul_pow, hr, Int.cast_mul, Int.cast_pow]
  have nk : k ≠ 0 := by
    rintro rfl
    exact ha (sq_eq_zero_iff.mp (by simpa using e))
  have d : k ∣ A.trace := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨p, e⟩
  obtain ⟨t, ht⟩ := d
  rw [ht, mul_pow] at e
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero 2 nk) e.symm⟩

theorem oddBlockTrace (sq : A * A = p • (1 : Matrix I I ℤ))
    (hp : p ≠ 0) (odd : Fintype.card I % 2 = 1) : A.trace ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgebraicClosure ℚ) (show 0 < 2 by decide)
  obtain ⟨k, hk, par, _⟩ := blockMultiplicityAux sq hr
  have nk : k ≠ 0 := by omega
  have nr : r ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hr
    exact hp (Int.cast_eq_zero.mp hr.symm)
  intro z
  rw [z, Int.cast_zero] at hk
  exact mul_ne_zero (Int.cast_ne_zero.mpr nk) nr hk.symm

theorem oddBlockDivisibility (sq : A * A = s ^ 2 • (1 : Matrix I I ℤ))
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ))
    (hs : s ≠ 0) (odd : Fintype.card I % 2 = 1) : s ∣ α :=
  blockDivisibility sq h (oddBlockTrace sq (pow_ne_zero 2 hs) odd)

/-- The signed multiplicity k controls both traces and the divisibility test. -/
theorem blockEquations (sq : A * A = s ^ 2 • (1 : Matrix I I ℤ))
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ)) (hs : s ≠ 0) :
    ∃ k : ℤ, A.trace = k*s ∧ s * U.trace = α*k ∧
      k % 2 = (Fintype.card I : ℤ) % 2 ∧
      -(Fintype.card I : ℤ) ≤ k ∧ k ≤ (Fintype.card I : ℤ) ∧ (k ≠ 0 → s ∣ α) := by
  obtain ⟨k, hk, hp, hl, hu⟩ := blockMultiplicity sq
  refine ⟨k, hk, ?_, hp, hl, hu, ?_⟩
  · apply mul_left_cancel₀ hs
    rw [← mul_assoc, ← pow_two, blockTrace sq h, hk, ← mul_assoc, mul_comm _ s]
  · intro nk
    exact blockDivisibility sq h (by rw [hk]; exact mul_ne_zero nk hs)

section Family
variable {J : Type} [Fintype J] {V : J → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {B C : (j : J) → Matrix (V j) (V j) ℤ} {a : J → ℤ}

/-- Only the *principal* blocks of U are needed. U may have off-block entries. -/
theorem familySquare (sq : ∀ j, B j * B j = p • (1 : Matrix (V j) (V j) ℤ))
    (h : ∀ j, B j * C j + C j * B j = (2 * a j) • (1 : Matrix (V j) (V j) ℤ))
    (hp : p ≠ 0) (nz : ∑ j, (C j).trace ≠ 0) :
    (∃ s : ℤ, p = s ^ 2) ∧ ∃ j, a j ≠ 0 := by
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero nz
  have nt : a j * (B j).trace ≠ 0 := by
    rw [← blockTrace (sq j) (h j)]
    exact mul_ne_zero hp hj
  obtain ⟨na, nb⟩ := mul_ne_zero_iff.mp nt
  exact ⟨blockSquare (sq j) nb, j, na⟩

theorem familyEquations (sq : ∀ j, B j * B j = s ^ 2 • (1 : Matrix (V j) (V j) ℤ))
    (h : ∀ j, B j * C j + C j * B j = (2 * a j) • (1 : Matrix (V j) (V j) ℤ))
    (hs : s ≠ 0) :
    ∃ k : J → ℤ, s * (∑ j, (C j).trace) = ∑ j, a j * k j ∧
      ∀ j, (B j).trace = k j*s ∧ k j % 2 = (Fintype.card (V j) : ℤ) % 2 ∧
        (k j ≠ 0 → s ∣ a j) := by
  choose k hk using fun j => blockEquations (sq j) (h j) hs
  refine ⟨k, ?_, fun j => ⟨(hk j).1, (hk j).2.2.1, (hk j).2.2.2.2.2⟩⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (hk j).2.1
end Family

end Pares
#print axioms Pares.eigenDivides
#print axioms Pares.blockDvdSq
#print axioms Pares.blockDivisibility
#print axioms Pares.blockMultiplicity
#print axioms Pares.blockSquare
#print axioms Pares.oddBlockTrace
#print axioms Pares.oddBlockDivisibility
#print axioms Pares.blockEquations
#print axioms Pares.familySquare
#print axioms Pares.familyEquations
