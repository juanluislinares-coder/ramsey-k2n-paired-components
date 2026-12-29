import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arithmetic part of the paired-row test. No imported numerical tables. -/
namespace Pares

def targets : List ℕ := [6,8,10,14,22,26,30,32,54,56,62,78,90]

def lower (s : ℕ) : ℕ := if s = 6 then 47 else s*s+s+1

/-- The last two odd components, with all even components pooled in e.
In the two-component case the opposite coefficients have magnitudes su and sv. -/
structure Sizes (b x s : ℕ) where
  l : ℕ
  r : ℕ
  e : ℕ
  count : l + r + e + 2 = 4*b
  lmin : s*s+s+1 ≤ l
  rmin : s*s+s+1 ≤ r
  evenPart : e = 0 ∨ s*s ≤ e
  leftResidue : s % 2 = 0 → l % 8 = 7
  rightResidue : s % 2 = 0 → r % 8 = 7
  plane : s = 10 → l ≠ 111
  spread : s < 2*(b-x)
  balance : e = 0 → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u*l = v*r ∧ s*(u+v) ≤ 2*(b-x)

def stop (b x s : ℕ) : Bool :=
  decide (4*b < 2*lower s + 2 ∨ 2*(b-x) ≤ s ∨
    (4*b < 2*lower s + s*s + 2 ∧
     (2*(b-x) < 2*s ∨
       (s % 2 = 0 ∧ 2*(b-x) < 10*s ∧
       ((2*b-1)%8 ≠ 7 ∨ (s = 10 ∧ 2*b-1 = 111))))))

theorem min_size {s l : ℕ} (h : s*s+s+1 ≤ l)
    (r : s % 2 = 0 → l % 8 = 7) : lower s ≤ l := by
  unfold lower
  split
  · subst s
    norm_num at h
    have := r (by decide)
    omega
  · exact h

theorem stop_sound {b x s : ℕ} (p : Sizes b x s)
    (test : stop b x s = true) : False := by
  have ml := min_size p.lmin p.leftResidue
  have mr := min_size p.rmin p.rightResidue
  have ct := p.count
  have width := p.spread
  unfold stop at test
  rw [decide_eq_true_eq] at test
  rcases test with short | narrow | ⟨third, two⟩
  · omega
  · omega
  have e0 : p.e = 0 := by rcases p.evenPart with h|h <;> omega
  obtain ⟨u,v,hu,hv,mul,cap⟩ := p.balance e0
  rcases two with small | ⟨even,cap',last⟩
  · have h := Nat.mul_le_mul_left s (show 2 ≤ u+v by omega)
    omega
  have lr := p.leftResidue even
  have rr := p.rightResidue even
  have close : u+v < 10 := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  have modeq : u*7 % 8 = v*7 % 8 := by
    have h := congrArg (· % 8) mul
    dsimp only at h
    rw [Nat.mul_mod,lr, Nat.mul_mod v p.r,rr] at h
    simpa only [Nat.mod_mul_mod] using h
  have uv : u = v := by omega
  rw [← uv] at mul
  have same := Nat.eq_of_mul_eq_mul_left hu mul
  rcases last with last|⟨hs,ha⟩
  · omega
  · exact p.plane hs (by omega)

def reps (q : ℕ) : Bool :=
  (List.range 20).any fun i => (List.range 20).any fun j => decide (i*i+j*j=q)

theorem reps_true {i j q : ℕ} (qmax : q < 400) (h : i*i+j*j=q) : reps q = true := by
  have hi : i < 20 := by nlinarith
  have hj : j < 20 := by nlinarith
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,List.any_eq_true.mpr
    ⟨j,List.mem_range.mpr hj,decide_eq_true h⟩⟩

def testRoot (b s : ℕ) : Bool :=
  let x := 2*b-1-s*s
  if 0 < x ∧ x ≤ b then
    !(reps (2*b-1+x)) || stop b x s
  else true

set_option maxHeartbeats 3000000 in
theorem table : (targets.all fun b => (List.range 14).all (testRoot b)) = true := by
  decide +kernel

theorem arithmetic {b x s : ℕ} (target : b ∈ targets) (small : b ≤ 90)
    (pos : 0 < x) (bound : x ≤ b) (sq : s*s+x+1=2*b)
    (repr : ∃ i j : ℕ, i*i+j*j=2*b-1+x) (p : Sizes b x s) : False := by
  have low : s < 14 := by nlinarith
  have h := List.all_eq_true.mp (List.all_eq_true.mp table b target) s (List.mem_range.mpr low)
  have eq : 2*b-1-s*s=x := by omega
  obtain ⟨i,j,hij⟩ := repr
  have r := reps_true (by omega : 2*b-1+x < 400) hij
  simp only [testRoot,eq,if_pos (And.intro pos bound),r,Bool.not_true,Bool.false_or] at h
  exact stop_sound p h

end Pares
