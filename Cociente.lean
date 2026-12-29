import Componentes

/-! # L4. Equitable partition for an anticommuting matrix. -/
namespace Pares
open Matrix Finset BorderD

variable {I : Type} [Fintype I]
variable {U G : Matrix I I ℤ} {A : Matrix I I ℚ}

/-- If U anticommutes with A, its kernel is stable under A. -/
theorem stableKernel (anti : A * rat U + rat U * A = 0) (v : I → ℚ)
    (hv : rat U *ᵥ v = 0) : rat U *ᵥ (A *ᵥ v) = 0 := by
  rw [mulVec_mulVec,eq_neg_of_add_eq_zero_right anti,neg_mulVec,← mulVec_mulVec,
    hv,mulVec_zero,neg_zero]

/-- Row sums over a component depend only on the component of the row. -/
theorem equitable (h : Blocks U G) (sym : (rat U)ᵀ = rat U)
    (anti : A * rat U + rat U * A = 0) (D : Part U)
    {i k : I} (same : part U i = part U k) :
    ∑ j ∈ block U D, A i j = ∑ j ∈ block U D, A k j := by
  classical
  let v : I → ℚ := fun j => if part U j = D then 1 else 0
  have hv : v ∈ LinearMap.ker (rat U)ᵀ.mulVecLin := by
    rw [kernel_iff U h.bal h.neg]
    exact fun j l e => by simp [v,e]
  have ha : A *ᵥ v ∈ LinearMap.ker (rat U)ᵀ.mulVecLin := by
    rw [sym,LinearMap.mem_ker,mulVecLin_apply] at hv ⊢
    exact stableKernel anti v hv
  have eq := (kernel_iff U h.bal h.neg _).mp ha i k same
  change (∑ j, A i j * v j) = ∑ j, A k j * v j at eq
  simp only [v,mul_ite,mul_one,mul_zero,← sum_filter] at eq
  exact eq

/-- The quotient M is defined by row sums, and satisfies the same square relation as A. -/
theorem L4 [DecidableEq I] [Fintype (Part U)] [DecidableEq (Part U)] {p : ℚ}
    (h : Blocks U G) (sym : (rat U)ᵀ = rat U)
    (anti : A * rat U + rat U * A = 0) (sq : A * A = p • (1 : Matrix I I ℚ)) :
    ∃ M : Matrix (Part U) (Part U) ℚ,
      (∀ (i : I) (D : Part U), ∑ j ∈ block U D, A i j = M (part U i) D) ∧
      M * M = p • (1 : Matrix (Part U) (Part U) ℚ) := by
  classical
  choose rep hr using (fun C : Part U => C.exists_rep)
  let M : Matrix (Part U) (Part U) ℚ := Matrix.of fun C D => ∑ j ∈ block U D, A (rep C) j
  have rows (i : I) (D : Part U) : ∑ j ∈ block U D, A i j = M (part U i) D :=
    equitable h sym anti D (hr (part U i)).symm
  refine ⟨M,rows,?_⟩
  ext C D
  obtain ⟨i,rfl⟩ := C.exists_rep
  calc
    (M * M) (part U i) D = ∑ E, ∑ k ∈ block U E, A i k * M (part U k) D := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro E _
      rw [← rows,sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [(mem_block U E k).mp hk]
    _ = ∑ k, A i k * M (part U k) D := sum_blocks U (fun k => A i k * M (part U k) D)
    _ = ∑ j ∈ block U D, (A * A) i j := by
      simp only [← rows,mul_sum,Matrix.mul_apply]
      rw [sum_comm]
    _ = (p • (1 : Matrix (Part U) (Part U) ℚ)) (part U i) D := by
      rw [sq]
      simp [Matrix.one_apply,Finset.sum_ite_eq,mem_block]

end Pares
#print axioms Pares.L4
