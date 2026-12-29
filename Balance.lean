import Criba
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

/-! # The short size test follows from the signed component equations. -/
namespace Pares

/-- The first two slots stand for the odd support components of A.
The remaining component, when absent, has size and coefficient zero. -/
structure ComponentData (b x s : ℕ) where
  l : ℕ
  r : ℕ
  e : ℕ
  count : l + r + e + 2 = 4*b
  zeroL : ∃ z : ℕ, l = s*s+z ∧ l-1 ≤ z*(z-1)
  zeroR : ∃ z : ℕ, r = s*s+z ∧ r-1 ≤ z*(z-1)
  evenPart : e = 0 ∨ s*s ≤ e
  leftResidue : s % 2 = 0 → l % 8 = 7
  rightResidue : s % 2 = 0 → r % 8 = 7
  plane : s = 10 → l ≠ 111
  α : ℤ
  β : ℤ
  γ : ℤ
  δ : ℤ
  divL : (s : ℤ) ∣ α
  divR : (s : ℤ) ∣ β
  zero : α*l + β*r + γ*e = 0
  active : α ≠ 0 ∨ β ≠ 0 ∨ (γ ≠ 0 ∧ 0 < e)
  capL : |α-δ| ≤ (b:ℤ)-x
  capR : |β-δ| ≤ (b:ℤ)-x
  capE : 0 < e → |γ-δ| ≤ (b:ℤ)-x

theorem size_from_zeros {s l : ℕ} (hs : 2 ≤ s)
    (h : ∃ z : ℕ, l = s*s+z ∧ l-1 ≤ z*(z-1)) : s*s+s+1 ≤ l := by
  obtain ⟨z,eq,le⟩ := h
  by_contra! sm
  have lt : z ≤ s := by omega
  have pos : 1 < s*s := by nlinarith
  by_cases hz : z = 0
  · subst z; simp at le; omega
  have hmul := Nat.mul_le_mul lt (show z-1 ≤ s-1 by omega)
  rw [Nat.mul_sub s, Nat.mul_one] at hmul
  omega

theorem wide {s l r e : ℕ} {a b c d m : ℤ}
    (hl : 0 < l) (hr : 0 < r) (da : (s:ℤ) ∣ a) (db : (s:ℤ) ∣ b)
    (ha : |a-d| ≤ m) (hb : |b-d| ≤ m) (hc : 0 < e → |c-d| ≤ m)
    (zero : a*l+b*r+c*e=0) (act : a ≠ 0 ∨ b ≠ 0 ∨ (c ≠ 0 ∧ 0 < e)) :
    (s:ℤ) < 2*m := by
  have any : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! none
    rw [none.1,none.2,zero_mul,zero_mul,zero_add,zero_add] at zero
    rcases act with a|b|⟨c,h⟩
    · exact a none.1
    · exact b none.2
    · exact (mul_ne_zero c (by omega)) zero
  have big {v : ℤ} (dv : (s:ℤ) ∣ v) (nz : v ≠ 0) : (s:ℤ) ≤ |v| :=
    Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dv)
  by_contra! small
  have side : d ≥ m ∨ d ≤ -m := by
    rcases any with na|nb
    · have := big da na; grind
    · have := big db nb; grind
  have nl : (0:ℤ) < l := by omega
  have nr : (0:ℤ) < r := by omega
  have strict : a*l ≠ 0 ∨ b*r ≠ 0 := any.imp (fun h => mul_ne_zero h nl.ne') (fun h => mul_ne_zero h nr.ne')
  by_cases he : 0 < e
  · specialize hc he
    rcases side with hd|hd
    · have pa : 0 ≤ a := by grind
      have pb : 0 ≤ b := by grind
      have pc : 0 ≤ c := by grind
      have ce := mul_nonneg pc (show 0 ≤ (e:ℤ) by omega)
      have al := mul_nonneg pa nl.le
      have br := mul_nonneg pb nr.le
      omega
    · have pa : a ≤ 0 := by grind
      have pb : b ≤ 0 := by grind
      have pc : c ≤ 0 := by grind
      have ce := mul_nonpos_of_nonpos_of_nonneg pc (show 0 ≤ (e:ℤ) by omega)
      have al := mul_nonpos_of_nonpos_of_nonneg pa nl.le
      have br := mul_nonpos_of_nonpos_of_nonneg pb nr.le
      omega
  · rw [show e=0 by omega, Nat.cast_zero,mul_zero,add_zero] at zero
    rcases side with hd|hd
    · have pa : 0 ≤ a := by grind
      have pb : 0 ≤ b := by grind
      have al := mul_nonneg pa nl.le
      have br := mul_nonneg pb nr.le
      omega
    · have pa : a ≤ 0 := by grind
      have pb : b ≤ 0 := by grind
      have al := mul_nonpos_of_nonpos_of_nonneg pa nl.le
      have br := mul_nonpos_of_nonpos_of_nonneg pb nr.le
      omega

theorem ComponentData.sizes {b x s : ℕ} (p : ComponentData b x s) (hs : 2 ≤ s) :
    Nonempty (Sizes b x s) := by
  have a := size_from_zeros hs p.zeroL
  have b' := size_from_zeros hs p.zeroR
  have hl : 0 < p.l := by omega
  have hr : 0 < p.r := by omega
  have w := wide hl hr p.divL p.divR p.capL p.capR p.capE p.zero p.active
  refine ⟨⟨p.l,p.r,p.e,p.count,a,b',p.evenPart,p.leftResidue,p.rightResidue,p.plane,
    by omega,?_⟩⟩
  intro h0
  have z := p.zero
  rw [h0,Nat.cast_zero,mul_zero,add_zero] at z
  have nl : (0:ℤ) < p.l := by omega
  have nr : (0:ℤ) < p.r := by omega
  have act := p.active
  have sign : (p.α < 0 ∧ 0 < p.β) ∨ (0 < p.α ∧ p.β < 0) := by
    rcases lt_trichotomy p.α 0 with h|h|h
    · left; refine ⟨h,?_⟩
      by_contra! bad
      linarith [mul_neg_of_neg_of_pos h nl,mul_nonpos_of_nonpos_of_nonneg bad nr.le]
    · rw [h,zero_mul,zero_add] at z
      have := (mul_eq_zero.mp z).resolve_right nr.ne'
      omega
    · right; refine ⟨h,?_⟩
      by_contra! bad
      linarith [mul_pos h nl,mul_nonneg bad nr.le]
  obtain ⟨u,hu⟩ := p.divL
  obtain ⟨v,hv⟩ := p.divR
  have us : u ≠ 0 := by intro e; rw [e,mul_zero] at hu; omega
  have vs : v ≠ 0 := by intro e; rw [e,mul_zero] at hv; omega
  have an : |p.α| = (s:ℤ)*u.natAbs := by rw [hu,abs_mul,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
  have bn : |p.β| = (s:ℤ)*v.natAbs := by rw [hv,abs_mul,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)]
  refine ⟨u.natAbs,v.natAbs,by omega,by omega,?_,?_⟩
  · have eq : |p.α| * p.l=|p.β| * p.r := by
      rcases sign with ⟨m,n⟩|⟨m,n⟩
      · rw [abs_of_neg m,abs_of_pos n];linarith
      · rw [abs_of_pos m,abs_of_neg n];linarith
    rw [an,bn,mul_assoc,mul_assoc (s:ℤ) (v.natAbs:ℤ)] at eq
    exact_mod_cast mul_left_cancel₀ (show (s:ℤ)≠0 by omega) eq
  · have hi : |p.α| + |p.β| ≤ 2*((b:ℤ)-x) := by
      have h := abs_le.mp p.capL
      have k := abs_le.mp p.capR
      rcases sign with ⟨m,n⟩|⟨m,n⟩
      · rw [abs_of_neg m,abs_of_pos n];omega
      · rw [abs_of_pos m,abs_of_neg n];omega
    rw [an,bn,← mul_add] at hi
    have h' : s*(u.natAbs+v.natAbs) + 2*x ≤ 2*b := by
      exact_mod_cast (show (s:ℤ)*((u.natAbs:ℤ)+v.natAbs) + 2*x ≤ 2*b by linarith)
    omega

theorem eliminate {b x s : ℕ} (target : b ∈ targets)
    (pos : 0 < x) (bound : x ≤ b) (sq : s*s+x+1=2*b)
    (repr : ∃ i j : ℕ, i*i+j*j=2*b-1+x) (p : ComponentData b x s) : False := by
  have limits : 6 ≤ b ∧ b ≤ 90 := by
    have all : (targets.all fun n => decide (6 ≤ n ∧ n ≤ 90)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all b target)
  have hs : 2 ≤ s := by nlinarith
  exact arithmetic target limits.2 pos bound sq repr (p.sizes hs).some

end Pares
