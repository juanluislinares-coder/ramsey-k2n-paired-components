import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-! # The off-diagonal parity in the Hadamard branch (x = 0)
The argument uses one row of the anticommutator at a time. -/

namespace Pares
open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I] {T N : Matrix I I ℤ} {a : ℤ}

structure HadamardPair (T N : Matrix I I ℤ) (a : ℤ) : Prop where
  size : (Fintype.card I : ℤ) = 4*a
  symT : ∀ i j, T i j = T j i
  symN : ∀ i j, N i j = N j i
  signsT : ∀ i j, T i j = 1 ∨ T i j = -1
  signsN : ∀ i j, N i j = 1 ∨ N i j = -1
  bal : ∀ i, ∑ j, N i j = 0
  sq : T * T = (4*a) • (1 : Matrix I I ℤ)

namespace HadamardPair

def total (B : Matrix I I ℤ) (i : I) : ℤ := ∑ j, B i j

omit [DecidableEq I] in
private theorem productTotal (A B : Matrix I I ℤ) (i : I) :
    total (A * B) i = ∑ j, A i j * total B j := by
  unfold total
  simp only [Matrix.mul_apply, mul_sum]
  rw [sum_comm]

omit [DecidableEq I] in
private theorem dotMod {A B : Matrix I I ℤ} (sa : ∀ i j, A i j = 1 ∨ A i j = -1)
    (sb : ∀ i j, B i j = 1 ∨ B i j = -1) (sym : ∀ i j, B i j = B j i)
    (i j : I) : 4 ∣ (A * B) i j - total A i - total B j + (Fintype.card I : ℤ) := by
  have d : 4 ∣ ∑ k, (A i k * B k j - A i k - B k j + 1) := by
    apply dvd_sum
    intro k _
    rcases sa i k with e|e <;> rcases sb k j with f|f <;> rw [e, f] <;> decide
  have s : ∑ k, B k j = total B j := sum_congr rfl fun k _ => sym k j
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, s, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at d
  exact d

theorem rowsMod (h : HadamardPair T N a) (i j : I) :
    4 ∣ total T i + total T j := by
  have d := dotMod h.signsT h.signsT h.symT i j
  rw [h.sq, smul_one_eq_diagonal, diagonal_apply, h.size] at d
  split at d <;> omega

theorem diagMod (h : HadamardPair T N a) (i : I) :
    8 ∣ (T*N + N*T) i i - 2 * total T i := by
  have d := dotMod h.signsT h.signsN h.symN i i
  have b : total N i = 0 := h.bal i
  have e : (N*T) i i = (T*N) i i := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [h.symN i j, h.symT j i, mul_comm]
  rw [Matrix.add_apply, e]
  rw [b, h.size] at d
  omega

/-- For u=T1 the difference ((N−T)u)ᵢ is −uᵢ² modulo eight.
Indeed, N−T has even entries and all uⱼ equal uᵢ modulo four. -/
theorem totalMod (h : HadamardPair T N a) (i : I) :
    8 ∣ total (T*N + N*T) i - 4*a + total T i * total T i := by
  have eq : total (T*T) i = 4*a := by
    rw [h.sq]
    simp [total, Matrix.one_apply]
  have zero : total (T*N) i = 0 := by
    rw [productTotal]
    exact sum_eq_zero fun j _ => by rw [show total N j = 0 from h.bal j, mul_zero]
  have d : 8 ∣ ∑ j, ((N i j - T i j) * (total T j - total T i)) := by
    apply dvd_sum
    intro j _
    have even : 2 ∣ N i j - T i j := by
      rcases h.signsN i j with e|e <;> rcases h.signsT i j with f|f <;> rw [e,f] <;> decide
    have four : 4 ∣ total T j - total T i := by
      have := h.rowsMod i i
      have s := h.rowsMod i j
      omega
    exact mul_dvd_mul even four
  have t : total (T*N + N*T) i = total (N*T) i := by
    change (∑ j, (T*N + N*T) i j) = _
    simp only [Matrix.add_apply, sum_add_distrib]
    exact (congrArg (· + total (N*T) i) zero).trans (zero_add _)
  simp only [mul_sub, sub_mul, sum_sub_distrib] at d
  rw [← productTotal, ← productTotal, ← sum_mul, ← sum_mul, h.bal, zero_mul, eq,
    zero_sub, sub_neg_eq_add] at d
  rw [t]
  exact d

omit [Fintype I] [DecidableEq I] in
private theorem squarePlusTwice {u : ℤ} (even : 2 ∣ u) : 8 ∣ u*u + 2*u := by
  obtain ⟨k, hk⟩ := even
  by_cases e : 2 ∣ k
  · obtain ⟨j, hj⟩ := e
    exact ⟨2*j*j+j, by rw [hk, hj]; ring⟩
  · have odd : 2 ∣ k - 1 := by omega
    obtain ⟨j, hj⟩ := odd
    exact ⟨2*j*j+3*j+1, by rw [hk, show k = 2*j+1 by omega]; ring⟩

/-- When row i of the anticommutator is supported on the pair {i,j},
the off-diagonal entry is congruent to 4a modulo eight. -/
theorem offMod (h : HadamardPair T N a) {i j : I} (ne : i ≠ j)
    (supp : ∀ k, k ≠ i → k ≠ j → (T*N + N*T) i k = 0) :
    8 ∣ (T*N + N*T) i j - 4*a := by
  have e : total (T*N + N*T) i = (T*N + N*T) i i + (T*N + N*T) i j := by
    unfold total
    rw [← sum_subset (subset_univ ({i,j} : Finset I))]
    · simp [ne]
    · intro k _ nk
      simp only [mem_insert, mem_singleton, not_or] at nk
      exact supp k nk.1 nk.2
  have d := h.totalMod i
  rw [e] at d
  have b := h.diagMod i
  have t := h.rowsMod i i
  have z := squarePlusTwice (show 2 ∣ total T i by omega)
  omega

theorem offOdd (h : HadamardPair T N a) (odd : a % 2 = 1)
    {i j : I} (ne : i ≠ j) (supp : ∀ k, k ≠ i → k ≠ j → (T*N + N*T) i k = 0) :
    (T*N + N*T) i j % 8 = 4 ∧ (T*N + N*T) i j / 4 % 2 = 1 := by
  have := h.offMod ne supp
  omega

end HadamardPair
end Pares
#print axioms Pares.HadamardPair.rowsMod
#print axioms Pares.HadamardPair.diagMod
#print axioms Pares.HadamardPair.totalMod
#print axioms Pares.HadamardPair.offMod
#print axioms Pares.HadamardPair.offOdd
