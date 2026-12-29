import Balance
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Zero counts in a symmetric weighing matrix of odd order -/
namespace Pares
open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℤ} {p : ℤ}

/-- The hypotheses refer to one principal block of A. -/
structure WeightBlock (A : Matrix I I ℤ) (p : ℤ) : Prop where
  sym : ∀ i j, A i j = A j i
  ternary : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1
  sq : A * A = p • (1 : Matrix I I ℤ)

namespace WeightBlock

def hole (A : Matrix I I ℤ) (i j : I) : ℤ := 1 - A i j * A i j

def common (A : Matrix I I ℤ) (i j : I) : ℤ := ∑ k, hole A i k * hole A j k

theorem holeCases (h : WeightBlock A p) (i j : I) : hole A i j = 0 ∨ hole A i j = 1 := by
  unfold hole
  rcases h.ternary i j with e|e|e <;> rw [e] <;> decide

theorem dot (h : WeightBlock A p) (i j : I) :
    ∑ k, A i k * A j k = if i = j then p else 0 := by
  calc
    _ = (A * A) i j := Finset.sum_congr rfl fun k _ => by rw [h.sym j k]
    _ = _ := by rw [h.sq, smul_one_eq_diagonal, diagonal_apply]

theorem row (h : WeightBlock A p) (i : I) :
    ∑ k, hole A i k = (Fintype.card I : ℤ) - p := by
  simp only [hole, sum_sub_distrib, h.dot, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem diagonal (h : WeightBlock A p) (i : I) :
    common A i i = (Fintype.card I : ℤ) - p := by
  rw [← h.row i]
  apply Finset.sum_congr rfl
  intro k _
  rcases h.holeCases i k with e|e <;> rw [e] <;> decide

theorem total (h : WeightBlock A p) (i : I) :
    ∑ j, common A i j = ((Fintype.card I : ℤ) - p) * ((Fintype.card I : ℤ) - p) := by
  unfold common
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, hole A i k * ((Fintype.card I : ℤ) - p) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, ← h.row k]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by unfold hole; rw [h.sym j k]
    _ = _ := by rw [← Finset.sum_mul, h.row i]

/-- Orthogonality forces an even overlap of the supports, so the number
of common zero positions of distinct rows is odd and hence positive. -/
theorem meet (h : WeightBlock A p) (odd : Fintype.card I % 2 = 1)
    {i j : I} (ne : i ≠ j) : 1 ≤ common A i j := by
  have d : 2 ∣ ∑ k, (hole A i k * hole A j k -
      (1 - A i k*A i k - A j k*A j k + A i k*A j k)) := by
    apply dvd_sum
    intro k _
    unfold hole
    rcases h.ternary i k with a|a|a <;> rcases h.ternary j k with b|b|b <;>
      rw [a,b] <;> decide
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    h.dot i i, h.dot j j, h.dot i j, if_pos rfl, if_pos rfl, if_neg ne, sum_const,
    card_univ, nsmul_eq_mul, mul_one] at d
  have pos : 0 ≤ common A i j := Finset.sum_nonneg fun k _ => mul_nonneg
    (by have := h.holeCases i k; omega) (by have := h.holeCases j k; omega)
  unfold common at *
  omega

theorem countZeros (h : WeightBlock A p) (odd : Fintype.card I % 2 = 1) :
    ∃ z : ℕ, (Fintype.card I : ℤ) = p + z ∧ Fintype.card I - 1 ≤ z*(z-1) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have nz : 0 ≤ (Fintype.card I : ℤ) - p := by
    rw [← h.row i]
    exact sum_nonneg fun k _ => by have := h.holeCases i k; omega
  have bound : (∑ _j ∈ univ.erase i, (1:ℤ)) ≤ ∑ j ∈ univ.erase i, common A i j :=
    sum_le_sum fun j hj => h.meet odd (ne_of_mem_erase hj).symm
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, mul_one,
    ← sub_eq_of_eq_add (sum_erase_add univ (common A i) (mem_univ i)).symm,
    h.total, h.diagonal] at bound
  let z := ((Fintype.card I : ℤ) - p).toNat
  have cz : (z : ℤ) = (Fintype.card I : ℤ) - p := Int.toNat_of_nonneg nz
  refine ⟨z, by omega, ?_⟩
  rw [← cz, ← Int.natCast_mul] at bound
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- This is the interface used by the size test in Balance.lean. -/
theorem oddSize {s : ℕ} (h : WeightBlock A ((s : ℤ) ^ 2))
    (odd : Fintype.card I % 2 = 1) (hs : 2 ≤ s) :
    s*s+s+1 ≤ Fintype.card I := by
  obtain ⟨z, hz, le⟩ := h.countZeros odd
  apply size_from_zeros hs
  rw [pow_two] at hz
  exact ⟨z, by exact_mod_cast hz, le⟩

end WeightBlock
end Pares
#print axioms Pares.WeightBlock.meet
#print axioms Pares.WeightBlock.countZeros
#print axioms Pares.WeightBlock.oddSize
