import BordeDNucleo

/-! # Recipe D. Exact ranks of the full matrix and each row block -/
open Matrix Finset Module
namespace BorderD
variable {I J : Type} [Fintype I] [Fintype J] (β : Matrix I J ℤ)

/-- Vectors constant on each component. -/
def pull : (Part β → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun f i := f (part β i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank-nullity gives the exact number of independent rows. -/
theorem rank_add_parts (bal : ∀ j, ∑ i, β i j = 0)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) :
    (rat β).rank + g β = Fintype.card I := by
  classical
  letI : Fintype (Part β) := Fintype.ofFinite _
  have inj : Function.Injective (pull β) := by
    intro f h same
    funext C
    obtain ⟨i,rfl⟩ := C.exists_rep
    exact congrFun same i
  have ker : LinearMap.ker (rat β)ᵀ.mulVecLin = LinearMap.range (pull β) := by
    ext x
    rw [kernel_iff β bal neg]
    constructor
    · intro h
      choose rep hr using (fun C : Part β => C.exists_rep)
      exact ⟨fun C => x (rep C), funext (fun i => h _ _ (hr (part β i)))⟩
    · rintro ⟨f,rfl⟩ i j e
      exact congrArg f e
  have rn := (rat β)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj,finrank_pi,finrank_pi] at rn
  rw [← Matrix.rank_transpose,g,Nat.card_eq_fintype_card]
  exact rn

/-- Every component is balanced, column by column. -/
theorem block_sum (bal : ∀ j, ∑ i, β i j = 0)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (C : Part β) (j : J) :
    ∑ i ∈ block β C, β i j = 0 := by
  classical
  let x : I → ℚ := fun i => if part β i = C then 1 else 0
  have hx : x ∈ LinearMap.ker (rat β)ᵀ.mulVecLin := by
    rw [kernel_iff β bal neg]
    exact fun i k h => by simp [x,h]
  have h : (∑ i, (β i j : ℚ) * x i) = 0 := congrFun (LinearMap.mem_ker.mp hx) j
  simp only [x,mul_ite,mul_one,mul_zero,← sum_filter,← Int.cast_sum] at h
  exact_mod_cast h

/-- The rows belonging to one connected component. -/
def rows (C : Part β) : Matrix (block β C) J ℤ :=
  β.submatrix (fun i => i.val) id

theorem block_kernel (bal : ∀ j, ∑ i, β i j = 0)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (C : Part β) (x : block β C → ℚ) :
    x ∈ LinearMap.ker (rat (rows β C))ᵀ.mulVecLin ↔ ∀ i j, x i = x j := by
  classical
  let y : I → ℚ := fun i => if hi : i ∈ block β C then x ⟨i,hi⟩ else 0
  have onBlock (i : block β C) : y i = x i := by simp [y,i.property]
  have extend : (rat β)ᵀ *ᵥ y = (rat (rows β C))ᵀ *ᵥ x := by
    funext j
    change (∑ i, (β i j : ℚ) * y i) = ∑ i : block β C, (β i j : ℚ) * x i
    rw [← sum_subset (subset_univ (block β C)) (fun i _ h => by simp [y,h]),← sum_coe_sort]
    exact sum_congr rfl fun i _ => by rw [onBlock]
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,← extend,← Matrix.mulVecLin_apply,
    ← LinearMap.mem_ker,kernel_iff β bal neg]
  constructor
  · intro h i j
    rw [← onBlock,← onBlock]
    exact h i j (((mem_block β C i).mp i.property).trans
      ((mem_block β C j).mp j.property).symm)
  · intro h i j e
    by_cases hi : i ∈ block β C
    · have hj := (mem_block β C j).mpr (e.symm.trans ((mem_block β C i).mp hi))
      exact (onBlock ⟨i,hi⟩).trans ((h _ ⟨j,hj⟩).trans (onBlock _).symm)
    · have hj : j ∉ block β C := fun hj => hi
        ((mem_block β C i).mpr (e.trans ((mem_block β C j).mp hj)))
      simp [y,hi,hj]

theorem block_rank (bal : ∀ j, ∑ i, β i j = 0)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (C : Part β) :
    (rat (rows β C)).rank + 1 = (block β C).card := by
  obtain ⟨i,hi⟩ := block_nonempty β C
  let u : block β C := ⟨i,hi⟩
  let f : ℚ →ₗ[ℚ] (block β C → ℚ) := {
    toFun t := fun _ => t
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective f := fun _ _ h => congrFun h u
  have ker : LinearMap.ker (rat (rows β C))ᵀ.mulVecLin = LinearMap.range f := by
    ext x
    rw [block_kernel β bal neg]
    exact ⟨fun h => ⟨x u,funext (h u)⟩, by rintro ⟨_,rfl⟩ _ _; rfl⟩
  have rn := (rat (rows β C))ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj,finrank_self,finrank_pi,Fintype.card_coe] at rn
  rw [← Matrix.rank_transpose]
  exact rn

end BorderD
#print axioms BorderD.rank_add_parts
#print axioms BorderD.block_sum
#print axioms BorderD.block_rank
