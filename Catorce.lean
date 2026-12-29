import Componentes
import Mathlib.Tactic.IntervalCases

/-! # Terminal certificate in order 14. The enumeration is separate.
All three pairs have the same two common live columns. -/
open Matrix Finset
namespace Pares

variable {I : Type} [Fintype I] {U G : Matrix I I ℤ}
def pairMask (U : Matrix I I ℤ) (i j k : I) : ℤ :=
  if U i k = 0 ∧ U j k = 0 then 1 else 0

structure Cut (U : Matrix I I ℤ) (i j k : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  uv : (U * Uᵀ) i j = 0
  uw : (U * Uᵀ) i k = 0
  vw : (U * Uᵀ) j k = 0
  two : ∑ a, pairMask U i j a = 2
  left : pairMask U i j = pairMask U i k
  right : pairMask U i j = pairMask U j k

theorem cut14 (h : Blocks U G) (comp : ∀ i j, U i j ≠ 0 → G i j = 0)
    {i j k : I} (c : Cut U i j k) : False := by
  have zero (x y : I) (ne : x ≠ y) (e : (U * Uᵀ) x y = 0) :
      ∑ a, G x a * G y a = 0 := by
    have v := h.off x y ne
    rw [e,neg_zero] at v
    exact abs_nonpos_iff.mp v
  have div : 4 ∣ ∑ a, (G i a * G j a + G i a * G k a +
      G j a * G k a + pairMask U i j a) := by
    apply dvd_sum
    intro a _
    have left := congrFun c.left a
    have right := congrFun c.right a
    by_cases z : pairMask U i j a = 0
    · have mul (x y : I) (p : pairMask U x y a = 0) : G x a * G y a = 0 := by
        by_cases hx : U x a = 0
        · have hy : U y a ≠ 0 := by intro hy; simp [pairMask,hx,hy] at p
          rw [comp y a hy,mul_zero]
        · rw [comp x a hx,zero_mul]
      simp [mul i j z,mul i k (left.symm.trans z),mul j k (right.symm.trans z),z]
    · have l : U i a = 0 ∧ U j a = 0 := by simpa [pairMask] using z
      have r : U k a = 0 := by simpa [pairMask,l.1,l.2] using left.symm
      have s := h.full i a
      have t := h.full j a
      have u := h.full k a
      simp only [l.1,l.2,r,zero_add] at s t u
      rcases s with s|s <;> rcases t with t|t <;> rcases u with u|u <;>
        norm_num [pairMask,l.1,l.2,s,t,u]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,zero i j c.ij c.uv,
    zero i k c.ik c.uw,zero j k c.jk c.vw,c.two] at div
  omega

theorem wrongWeight (z t : ℤ) (w : z = 12 ∨ z = 36 ∨ z = 44 ∨ z = 52 ∨ z = 56)
    (g : z + t*t = 64) : False := by
  have u : -8 ≤ t := by nlinarith [show 0 ≤ z by omega]
  have v : t ≤ 8 := by nlinarith [show 0 ≤ z by omega]
  interval_cases t <;> norm_num at g <;> omega

end Pares
