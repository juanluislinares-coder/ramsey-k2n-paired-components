import BordeDBase
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The kernel of the transpose consists of the component labels -/
open Matrix Finset
namespace BorderD
variable {I J : Type} [Fintype I] [Fintype J] (β : Matrix I J ℤ)

/-- Rational realization of the sign matrix. -/
def rat : Matrix I J ℚ := β.map (Int.cast : ℤ → ℚ)

omit [Fintype I] in
theorem gram_cast (i j : I) :
    (rat β * (rat β)ᵀ) i j = ((β * βᵀ) i j : ℚ) := by
  simp [Matrix.mul_apply,rat]

theorem row_zero (bal : ∀ j, ∑ i, β i j = 0) (i : I) :
    ∑ j, (β * βᵀ) i j = 0 := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [sum_comm]
  simp only [← mul_sum,bal,mul_zero,sum_const_zero]

/-- With nonnegative row sums and nonpositive off-diagonal entries, the Gram
matrix is a weighted Laplacian. Vanishing energy forces equality across
each edge. All calculations are in the rationals. -/
private theorem constant_edge (pos : ∀ i, 0 ≤ ∑ j, (β * βᵀ) i j)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (x : I → ℚ)
    (hx : (rat β * (rat β)ᵀ) *ᵥ x = 0) (i j : I) (edge : (graph β).Adj i j) :
    x i = x j := by
  let P := rat β * (rat β)ᵀ
  let A : I → I → ℚ := fun u v => x u * (P u v * x v - P u v * x u)
  have nonpos : ∑ u, ∑ v, A u v ≤ 0 := by
    apply sum_nonpos
    intro u _
    have xp : ∑ v, P u v * x v = 0 := congrFun hx u
    have rows : 0 ≤ ∑ v, P u v := by
      simp only [P,gram_cast,← Int.cast_sum]
      exact_mod_cast pos u
    simp only [A,← mul_sum,sum_sub_distrib,xp,← sum_mul]
    nlinarith [mul_nonneg rows (sq_nonneg (x u))]
  have form (u v : I) : A u v + A v u = -((β * βᵀ) u v : ℚ) * (x u - x v)^2 := by
    simp only [A,P,gram_cast,gram_symm β v u]
    ring
  have nn (u v : I) : 0 ≤ A u v + A v u := by
    rw [form]
    by_cases h : u = v
    · simp [h]
    exact mul_nonneg (neg_nonneg.mpr (by exact_mod_cast neg u v h)) (sq_nonneg _)
  have total : ∑ u, ∑ v, (A u v + A v u) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun u _ => sum_nonneg fun v _ => nn u v)
    simp only [sum_add_distrib]
    exact add_nonpos nonpos (by rw [sum_comm]; exact nonpos)
  have row := (sum_eq_zero_iff_of_nonneg
    (fun u _ => sum_nonneg (fun v _ => nn u v))).mp total i (mem_univ _)
  have z := (sum_eq_zero_iff_of_nonneg (fun v _ => nn i v)).mp row j (mem_univ _)
  rw [form] at z
  have lt : ((β * βᵀ) i j : ℚ) < 0 := by exact_mod_cast edge.2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left
    (neg_ne_zero.mpr lt.ne)))

theorem kernel_constant (pos : ∀ i, 0 ≤ ∑ j, (β * βᵀ) i j)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (x : I → ℚ)
    (hx : (rat β * (rat β)ᵀ) *ᵥ x = 0) (i j : I) (hij : part β i = part β j) :
    x i = x j := by
  have reach : (graph β).Reachable i j := SimpleGraph.ConnectedComponent.exact hij
  obtain ⟨w⟩ := reach
  induction w with
  | nil => rfl
  | cons edge _ ih => exact (constant_edge β pos neg x hx _ _ edge).trans (ih (by
      exact (SimpleGraph.ConnectedComponent.sound edge.reachable).symm.trans hij))

theorem kernel_iff (bal : ∀ j, ∑ i, β i j = 0)
    (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0) (x : I → ℚ) :
    x ∈ LinearMap.ker (rat β)ᵀ.mulVecLin ↔
      ∀ i j, part β i = part β j → x i = x j := by
  rw [← Matrix.ker_mulVecLin_transpose_mul_self,Matrix.transpose_transpose,
    LinearMap.mem_ker,Matrix.mulVecLin_apply]
  constructor
  · intro hx i j hij
    exact kernel_constant β (fun i => (row_zero β bal i).ge) neg x hx i j hij
  · intro h
    funext i
    change ∑ j, (rat β * (rat β)ᵀ) i j * x j = 0
    calc
      _ = ∑ j, ((β * βᵀ) i j : ℚ) * x i := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [gram_cast]
        by_cases e : part β i = part β j
        · rw [h i j e]
        · rw [separation β neg e]; simp
      _ = 0 := by rw [← sum_mul,← Int.cast_sum,row_zero β bal,Int.cast_zero,zero_mul]

end BorderD
#print axioms BorderD.kernel_iff
