import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite

/-! # Recipe D with a border. The negative Gram graph -/
open Matrix Finset
namespace BorderD
variable {I J : Type} [Fintype J] (β : Matrix I J ℤ)

theorem gram_symm (i j : I) : (β * βᵀ) i j = (β * βᵀ) j i := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]

/-- Vertices are the row indices. Only strictly negative inner products
join two distinct rows. -/
def graph : SimpleGraph I where
  Adj i j := i ≠ j ∧ (β * βᵀ) i j < 0
  symm := fun i j h => ⟨h.1.symm,(gram_symm β j i).trans_lt h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Part := (graph β).ConnectedComponent
abbrev part := (graph β).connectedComponentMk
noncomputable def g : ℕ := Nat.card (Part β)

/-- Rows in different components are orthogonal. -/
theorem separation (neg : ∀ i j, i ≠ j → (β * βᵀ) i j ≤ 0)
    {i j : I} (h : part β i ≠ part β j) : (β * βᵀ) i j = 0 := by
  have ne : i ≠ j := fun e => h (congrArg (part β) e)
  exact (neg i j ne).eq_or_lt.resolve_right fun lt =>
    h (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (show (graph β).Adj i j from ⟨ne,lt⟩)))

variable [Fintype I]

noncomputable def block (C : Part β) : Finset I := by
  classical exact univ.filter fun i => part β i = C

theorem mem_block (C : Part β) (i : I) : i ∈ block β C ↔ part β i = C := by
  classical simp [block]

theorem block_nonempty (C : Part β) : (block β C).Nonempty := by
  obtain ⟨i,hi⟩ := C.exists_rep
  exact ⟨i,(mem_block β C i).mpr hi⟩

theorem blocks_disjoint {C D : Part β} (ne : C ≠ D) :
    Disjoint (block β C) (block β D) := by
  exact Finset.disjoint_left.mpr fun i hi hj =>
    ne (((mem_block β C i).mp hi).symm.trans ((mem_block β D i).mp hj))

theorem sum_blocks [Fintype (Part β)] {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ C, ∑ i ∈ block β C, f i = ∑ i, f i := by
  classical
  exact Finset.sum_fiberwise univ (part β) f

theorem card_blocks [Fintype (Part β)] : ∑ C, (block β C).card = Fintype.card I := by
  simpa using sum_blocks β (fun _ => (1 : ℕ))

end BorderD
#print axioms BorderD.separation
#print axioms BorderD.card_blocks
