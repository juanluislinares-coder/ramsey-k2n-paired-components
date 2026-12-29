import BordeDRango

/-! # Components of the Gram graph of U. L1 and L2. -/
namespace Pares
open Matrix Finset BorderD

variable {I : Type} [Fintype I]

/-- We use column sums for U: symmetry identifies them with row sums.
The entries of U and G need only sum to signs for L2. -/
structure Blocks (U G : Matrix I I ℤ) : Prop where
  bal : ∀ j, ∑ i, U i j = 0
  off : ∀ i j, i ≠ j → |(G * Gᵀ) i j| ≤ -(U * Uᵀ) i j
  full : ∀ i j, U i j + G i j = 1 ∨ U i j + G i j = -1

variable {U G : Matrix I I ℤ}

theorem Blocks.neg (h : Blocks U G) (i j : I) (ne : i ≠ j) :
    (U * Uᵀ) i j ≤ 0 := by
  have := h.off i j ne
  exact neg_nonneg.mp ((abs_nonneg _).trans this)

theorem L1 (h : Blocks U G) (C : Part U) (j : I) :
    ∑ i ∈ block U C, U i j = 0 := block_sum U h.bal h.neg C j

def imageBlock (G : Matrix I I ℤ) (S : Finset I) (j : I) := ∑ i ∈ S, G i j

theorem imageOdd (h : Blocks U G) {C : Part U} (odd : Odd (block U C).card)
    (j : I) : Odd (imageBlock G (block U C) j) := by
  have d : 2 ∣ ∑ i ∈ block U C, (U i j + G i j - 1) := by
    apply dvd_sum
    intro i _
    rcases h.full i j with hj|hj <;> rw [hj] <;> decide
  rw [sum_sub_distrib,sum_add_distrib,L1 h,zero_add,sum_const,nsmul_eq_mul,mul_one] at d
  obtain ⟨k,hk⟩ := odd
  unfold imageBlock
  exact ⟨(∑ i ∈ block U C, G i j)/2,by omega⟩

theorem imagesPerp (h : Blocks U G) {C D : Part U} (ne : C ≠ D) :
    ∑ j, imageBlock G (block U C) j * imageBlock G (block U D) j = 0 := by
  simp only [imageBlock,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  have diff : part U k ≠ part U i := by
    rw [(mem_block U C k).mp hk,(mem_block U D i).mp hi]
    exact ne
  have neq : k ≠ i := fun e => diff (congrArg (part U) e)
  have b := h.off k i neq
  rw [separation U h.neg diff,neg_zero] at b
  exact abs_nonpos_iff.mp b

theorem oddTriangle (n : Fintype.card I % 4 = 2) (x y z : I → ℤ)
    (ox : ∀ i, Odd (x i)) (oy : ∀ i, Odd (y i)) (oz : ∀ i, Odd (z i))
    (xy : ∑ i, x i*y i=0) (xz : ∑ i, x i*z i=0) (yz : ∑ i, y i*z i=0) : False := by
  have d : 4 ∣ ∑ i, (x i*y i + x i*z i + y i*z i + 1) := by
    apply dvd_sum
    intro i _
    obtain ⟨k,hk⟩ := ox i
    obtain ⟨l,hl⟩ := oy i
    obtain ⟨m,hm⟩ := oz i
    exact ⟨k*l+k*m+l*m+k+l+m+1, by rw [hk,hl,hm]; ring⟩
  simp only [sum_add_distrib,xy,xz,yz,sum_const,card_univ,nsmul_eq_mul,mul_one] at d
  omega

theorem L2 (h : Blocks U G) (n : Fintype.card I % 4 = 2)
    {C D E : Part U} (oc : Odd (block U C).card) (od : Odd (block U D).card)
    (oe : Odd (block U E).card) : C=D ∨ C=E ∨ D=E := by
  by_contra! e
  exact oddTriangle n _ _ _ (imageOdd h oc) (imageOdd h od) (imageOdd h oe)
    (imagesPerp h e.1) (imagesPerp h e.2.1) (imagesPerp h e.2.2)

end Pares
