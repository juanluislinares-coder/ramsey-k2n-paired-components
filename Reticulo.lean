import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-! # The lattice step in L6 and in the 2-adic argument

K can be a local field and Z its ring of integers. We work with representatives
in the lattice, without choosing bases or representatives of residue classes.
The dual-of-intersection identity is an explicit hypothesis.
-/
namespace Pares
namespace Lattice

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Membership in the principal ideal dZ, viewed inside the field. -/
def multiple (Z : Subring K) (d t : K) : Prop := ∃ k ∈ Z, t = d * k

/-- Membership in the dual of L. -/
def inDual (Z : Subring K) (B : V →ₗ[K] V →ₗ[K] K) (L : AddSubgroup V) (v : V) : Prop :=
  ∀ z ∈ L, B v z ∈ Z

/-- The dual of the intersection is L + (1/d)L'. -/
def dualSum (Z : Subring K) (B : V →ₗ[K] V →ₗ[K] K) (L L' : AddSubgroup V) (d : K) : Prop :=
  ∀ v, inDual Z B (L ⊓ L') v ↔ ∃ a ∈ L, ∃ b ∈ L', v = a + d⁻¹ • b

variable {Z : Subring K} {B : V →ₗ[K] V →ₗ[K] K} {L L' : AddSubgroup V} {d : K}

theorem perp_dual (hd : d ≠ 0) (c : V) :
    (∀ z ∈ L, multiple Z d (B c z)) ↔ inDual Z B L (d⁻¹ • c) := by
  constructor
  · intro h z hz
    obtain ⟨k,hk,eq⟩ := h z hz
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,eq,inv_mul_cancel_left₀ hd]
    exact hk
  · intro h z hz
    refine ⟨B (d⁻¹ • c) z,h z hz,?_⟩
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hd]

/-- In L/dL the image of L ∩ L' equals its own perpendicular. -/
theorem L6_perp (dual : dualSum Z B L L' d) (hd : d ≠ 0)
    (stable : ∀ a ∈ L, d • a ∈ L) {c : V} (hc : c ∈ L) :
    (∀ z ∈ L ⊓ L', multiple Z d (B c z)) ↔
    ∃ a ∈ L, ∃ b ∈ L ⊓ L', c = d • a + b := by
  rw [perp_dual hd,dual]
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    have eq := congrArg (fun v : V => d • v) e
    dsimp only at eq
    rw [smul_add,smul_inv_smul₀ hd,smul_inv_smul₀ hd] at eq
    have h : b ∈ L := by
      rw [eq_sub_iff_add_eq'.mpr eq.symm]
      exact L.sub_mem hc (stable a ha)
    exact ⟨a,ha,b,⟨h,hb⟩,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,b,hb.2,by rw [smul_add,inv_smul_smul₀ hd]⟩

/-- A 2-adic lift of a class in the image has square in 4Z. Only
integrality of B on L, implied by self-duality, is needed here. -/
theorem V_norm4 [NeZero (2 : K)] (dual : dualSum Z B L L' 2)
    (sym : ∀ u v, B u v = B v u) (integral : ∀ a ∈ L, inDual Z B L a)
    (norm : ∀ b ∈ L', multiple Z 4 (B b b))
    {c : V} (hc : c ∈ L) (perp : ∀ z ∈ L ⊓ L', multiple Z 2 (B c z)) :
    multiple Z 4 (B c c) := by
  have stable : ∀ a ∈ L, (2 : K) • a ∈ L := by
    intro a ha
    rw [two_smul]
    exact L.add_mem ha ha
  obtain ⟨a,ha,b,hb,rfl⟩ := (L6_perp dual two_ne_zero stable hc).mp perp
  obtain ⟨k,hk,eq⟩ := norm b hb.2
  refine ⟨B a a + B a b + k,Z.add_mem (Z.add_mem (integral a ha a ha)
    (integral a ha b hb.1)) hk,?_⟩
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,eq,sym b a]
  ring

/-- If Q preserves the intersection, its characteristic vector c pairs to
zero there modulo 2. Consequently the norm of c vanishes modulo 4. -/
theorem V_characteristic [NeZero (2 : K)] (dual : dualSum Z B L L' 2)
    (sym : ∀ u v, B u v = B v u) (integral : ∀ a ∈ L, inDual Z B L a)
    (norm : ∀ b ∈ L', multiple Z 4 (B b b))
    {Q : V → V} (stable : ∀ z ∈ L ⊓ L', Q z ∈ L ⊓ L')
    {c : V} (hc : c ∈ L) (char : ∀ z ∈ L, multiple Z 2 (B c z - B z (Q z))) :
    multiple Z 4 (B c c) := by
  apply V_norm4 dual sym integral norm hc
  intro z hz
  have per : ∀ y ∈ L ⊓ L', multiple Z 2 (B z y) :=
    (L6_perp dual two_ne_zero (fun a ha => by rw [two_smul]; exact L.add_mem ha ha) hz.1).mpr
      ⟨0,L.zero_mem,z,hz,by rw [smul_zero,zero_add]⟩
  obtain ⟨j,hj,ej⟩ := char z hz.1
  obtain ⟨k,hk,ek⟩ := per (Q z) (stable z hz)
  refine ⟨j+k,Z.add_mem hj hk,?_⟩
  rw [mul_add,← ej,← ek,sub_add_cancel]

end Lattice
end Pares
#print axioms Pares.Lattice.L6_perp
#print axioms Pares.Lattice.V_characteristic
#print axioms Pares.Lattice.V_norm4
