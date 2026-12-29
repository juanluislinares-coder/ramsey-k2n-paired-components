import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-! # The final parity argument for up to three support components

A missing component is represented by size, signed multiplicity and defect zero.
The bounds and residues supplied by binary code theory are explicit hypotheses. -/

namespace Pares

structure TraceSlot where
  n : ℕ
  k : ℤ
  a : ℤ
  parity : k % 2 = (n : ℤ) % 2

namespace TraceSlot
variable {x y z : TraceSlot} {s u c : ℤ} {i j l : ℕ}

structure DefectAt (x : TraceSlot) (d : ℕ) : Prop where
  lower : -(d : ℤ) ≤ x.k
  upper : x.k ≤ d
  zero : d = 0 → x.n % 8 = 0
  one : d = 1 → x.n % 8 = 1 ∨ x.n % 8 = 7

private theorem eqsZero (h : DefectAt x 0) :
    x.k = 0 ∧ 8 ∣ x.a * (x.n : ℤ) := by
  have := h.zero rfl
  exact ⟨by have := h.lower; have := h.upper; omega,
    dvd_mul_of_dvd_right (show (8:ℤ) ∣ (x.n : ℤ) by omega) _⟩

/-- A single block with defect two cannot account for the trace.
If the other two defects are zero its length is 6 modulo 8, so the
weighted balance forces its coefficient to be divisible by four. -/
private theorem noDouble (size : (x.n + y.n + z.n) % 8 = 6)
    (balance : x.a*x.n + y.a*y.n + z.a*z.n = 0)
    (res : (x.a*x.k + y.a*y.k + z.a*z.k) % 8 = 4)
    (hy : DefectAt y 0) (hz : DefectAt z 0) : False := by
  obtain ⟨ky, ay⟩ := eqsZero hy
  obtain ⟨kz, az⟩ := eqsZero hz
  have yn := hy.zero rfl
  have zn := hz.zero rfl
  have nx : (x.n : ℤ) % 8 = 6 := by omega
  have ax : (x.a * (x.n : ℤ)) % 8 = 0 := by omega
  rw [Int.mul_emod, nx] at ax
  have ax4 : 4 ∣ x.a := by omega
  have kx2 : 2 ∣ x.k := by have := x.parity; omega
  have axk : 8 ∣ x.a*x.k := mul_dvd_mul ax4 kx2
  rw [ky, kz, mul_zero, mul_zero, add_zero, add_zero] at res
  omega

/-- With s ≡ 2 mod 4, two sizes are 7 mod 8 and the third is 0 mod 8,
in some order. No divisibility assumption on the coefficients is needed. -/
theorem evenResidues (hs : s % 4 = 2) (hu : u % 4 = 2)
    (size : (x.n + y.n + z.n) % 8 = 6)
    (balance : x.a*x.n + y.a*y.n + z.a*z.n = 0)
    (tr : s*u = x.a*x.k + y.a*y.k + z.a*z.k)
    (hx : DefectAt x i) (hy : DefectAt y j) (hz : DefectAt z l) (d : i+j+l ≤ 2) :
    (x.n % 8 = 7 ∧ y.n % 8 = 7 ∧ z.n % 8 = 0) ∨
    (x.n % 8 = 7 ∧ y.n % 8 = 0 ∧ z.n % 8 = 7) ∨
    (x.n % 8 = 0 ∧ y.n % 8 = 7 ∧ z.n % 8 = 7) := by
  have res : (x.a*x.k + y.a*y.k + z.a*z.k) % 8 = 4 := by
    rw [← tr, Int.mul_emod]
    have s' : s % 8 = 2 ∨ s % 8 = 6 := by omega
    rcases s' with a|a <;> rw [a] <;> omega
  have ix : i < 2 := by
    by_contra! bad
    exact noDouble size balance res (by rwa [show j = 0 by omega] at hy)
      (by rwa [show l = 0 by omega] at hz)
  have iy : j < 2 := by
    by_contra! bad
    exact noDouble (x:=y) (y:=x) (z:=z) (by omega) (by omega) (by omega)
      (by rwa [show i = 0 by omega] at hx) (by rwa [show l = 0 by omega] at hz)
  have iz : l < 2 := by
    by_contra! bad
    exact noDouble (x:=z) (y:=x) (z:=y) (by omega) (by omega) (by omega)
      (by rwa [show i = 0 by omega] at hx) (by rwa [show j = 0 by omega] at hy)
  have x0 := hx.zero
  have x1 := hx.one
  have y0 := hy.zero
  have y1 := hy.one
  have z0 := hz.zero
  have z1 := hz.one
  omega

/-- The unused slot may carry an arbitrary coefficient. -/
def SameParity (x : TraceSlot) (c : ℤ) : Prop :=
  x.a % 2 = c % 2 ∨ (x.n = 0 ∧ x.k = 0)

private theorem sameWeight (h : SameParity x c) (hc : c % 2 = 0) :
    4 ∣ x.a*x.k - x.a*x.n := by
  rcases h with e|⟨n,k⟩
  · rw [← mul_sub]
    have := x.parity
    exact mul_dvd_mul (show 2 ∣ x.a by omega) (show 2 ∣ x.k - (x.n : ℤ) by omega)
  · simp [n,k]

private theorem oddWeight (h : SameParity x c) (hc : c % 2 = 1) (hn : x.n % 2 = 0) :
    4 ∣ x.a*x.n - (x.n : ℤ) := by
  rcases h with e|⟨n,_⟩
  · rw [← sub_one_mul]
    exact mul_dvd_mul (show 2 ∣ x.a - 1 by omega) (show 2 ∣ (x.n : ℤ) by omega)
  · simp [n]

/-- With s odd the common coefficient parity is odd, and precisely two sizes
are odd. This part does not require binary code theory. -/
theorem oddResidues (hs : s % 2 = 1) (hu : u % 4 = 2)
    (size : (x.n + y.n + z.n) % 4 = 2)
    (balance : x.a*x.n + y.a*y.n + z.a*z.n = 0)
    (tr : s*u = x.a*x.k + y.a*y.k + z.a*z.k)
    (hx : SameParity x c) (hy : SameParity y c) (hz : SameParity z c) :
    c % 2 = 1 ∧ ((x.n % 2 = 1 ∧ y.n % 2 = 1 ∧ z.n % 2 = 0) ∨
      (x.n % 2 = 1 ∧ y.n % 2 = 0 ∧ z.n % 2 = 1) ∨
      (x.n % 2 = 0 ∧ y.n % 2 = 1 ∧ z.n % 2 = 1)) := by
  have res : (x.a*x.k + y.a*y.k + z.a*z.k) % 4 = 2 := by
    rw [← tr, Int.mul_emod, hu]
    omega
  have hc : c % 2 = 1 := by
    by_contra bad
    have e : c % 2 = 0 := by omega
    have a := sameWeight hx e
    have b := sameWeight hy e
    have d := sameWeight hz e
    omega
  refine ⟨hc, ?_⟩
  by_contra! bad
  have a := oddWeight hx hc (by omega)
  have b := oddWeight hy hc (by omega)
  have d := oddWeight hz hc (by omega)
  omega
end TraceSlot
end Pares

#print axioms Pares.TraceSlot.evenResidues
#print axioms Pares.TraceSlot.oddResidues
