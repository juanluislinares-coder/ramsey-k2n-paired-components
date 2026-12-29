import Cociente
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Ring.Parity

/-! # L5. An even number of components. -/
namespace Pares
open Matrix BorderD Module

/-- Invertible anticommuting endomorphisms force even dimension by determinants. -/
theorem evenDimension {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f g : V →ₗ[ℚ] V) (hf : LinearMap.ker f = ⊥) (hg : LinearMap.ker g = ⊥)
    (anti : f.comp g = (-1 : ℚ) • (g.comp f)) : Even (finrank ℚ V) := by
  have df : f.det ≠ 0 := fun e => LinearMap.det_eq_zero_iff_ker_ne_bot.mp e hf
  have dg : g.det ≠ 0 := fun e => LinearMap.det_eq_zero_iff_ker_ne_bot.mp e hg
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℚ) ≠ 1)).mp
  apply mul_right_cancel₀ (mul_ne_zero dg df)
  rw [one_mul,← LinearMap.det_comp,← LinearMap.det_smul,← anti,LinearMap.det_comp,
    LinearMap.det_comp,mul_comm]

variable {I : Type} [Fintype I]

/-- On its image a symmetric matrix is injective. A preserves that image by
anticommutation and is injective because A squared is a nonzero scalar. -/
theorem evenRank [DecidableEq I] {A V : Matrix I I ℚ} {p : ℚ}
    (sym : Vᵀ = V) (anti : A * V + V * A = 0)
    (sq : A * A = p • (1 : Matrix I I ℚ)) (hp : p ≠ 0) : Even V.rank := by
  let R := LinearMap.range V.mulVecLin
  have imV : ∀ x ∈ R, V.mulVecLin x ∈ R := fun x _ => ⟨x,rfl⟩
  have imA : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨x,rfl⟩
    refine ⟨-(A *ᵥ x),?_⟩
    simp only [mulVecLin_apply,mulVec_neg,mulVec_mulVec,eq_neg_of_add_eq_zero_left anti,
      neg_mulVec]
  let f : R →ₗ[ℚ] R := A.mulVecLin.restrict imA
  let g : R →ₗ[ℚ] R := V.mulVecLin.restrict imV
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have e : A *ᵥ x.val = 0 := congrArg Subtype.val hx
    have e' : A *ᵥ (A *ᵥ x.val) = 0 := by rw [e,mulVec_zero]
    rw [mulVec_mulVec,sq,smul_mulVec,one_mulVec] at e'
    exact Subtype.ext ((smul_eq_zero.mp e').resolve_left hp)
  have hg : LinearMap.ker g = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨_,x,rfl⟩ hx
    have e : V *ᵥ (V *ᵥ x) = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    change V.mulVecLin x = 0
    rw [← LinearMap.mem_ker,← ker_mulVecLin_transpose_mul_self,sym,
      LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec]
    exact e
  apply evenDimension f g hf hg
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply,neg_smul,one_smul]
  apply Subtype.ext
  change A *ᵥ (V *ᵥ x.val) = -(V *ᵥ (A *ᵥ x.val))
  rw [mulVec_mulVec,mulVec_mulVec,eq_neg_of_add_eq_zero_left anti,neg_mulVec]

/-- The dimension of the kernel is the component count. In even ambient
dimension, the number of components must therefore be even as well. -/
theorem L5 [DecidableEq I] {U G : Matrix I I ℤ} {A : Matrix I I ℚ} {p : ℚ}
    (h : Blocks U G) (sym : (rat U)ᵀ = rat U) (anti : A * rat U + rat U * A = 0)
    (sq : A * A = p • (1 : Matrix I I ℚ)) (hp : p ≠ 0)
    (n : Even (Fintype.card I)) : Even (g U) := by
  have rn := rank_add_parts U h.bal h.neg
  have er := evenRank sym anti sq hp
  rw [Nat.even_iff] at n er ⊢
  omega

/-- In positive even order the graph cannot be connected. -/
theorem L5_lower [DecidableEq I] [Nonempty I] {U G : Matrix I I ℤ} {A : Matrix I I ℚ}
    {p : ℚ} (h : Blocks U G) (sym : (rat U)ᵀ = rat U) (anti : A * rat U + rat U * A = 0)
    (sq : A * A = p • (1 : Matrix I I ℚ)) (hp : p ≠ 0)
    (n : Even (Fintype.card I)) : 2 ≤ g U := by
  have even := Nat.even_iff.mp (L5 h sym anti sq hp n)
  haveI : Nonempty (Part U) := Nonempty.map (part U) inferInstance
  have pos : 0 < g U := Nat.card_pos
  omega

end Pares
#print axioms Pares.evenRank
#print axioms Pares.L5
#print axioms Pares.L5_lower
