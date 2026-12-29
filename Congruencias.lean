import Componentes
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace congruences and the integral quadratic form. -/
namespace Pares
open Matrix Finset

variable {I : Type} [Fintype I] {U G : Matrix I I ℤ}

omit [Fintype I] in
private theorem twiceEntries (F : I → I → ℤ) (sym : ∀ i j, F i j = F j i)
    (ev : ∀ i j, 2 ∣ F i j) (s : Finset I) :
    4 ∣ (∑ i ∈ s, ∑ j ∈ s, F i j) - ∑ i ∈ s, F i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi, sum_add_distrib]
    have eq : (∑ j ∈ s, F j i) = ∑ j ∈ s, F i j :=
      sum_congr rfl (fun j _ => sym _ _)
    rw [eq]
    have h : 2 ∣ ∑ j ∈ s, F i j := dvd_sum (fun j _ => ev i j)
    omega

private theorem evenQuad (a : ℤ) : 2 ∣ a ^ 2 - a := by
  rcases Int.even_or_odd a with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨2*k*k-k, by rw [hk]; ring⟩
  · exact ⟨2*k*k+k, by rw [hk]; ring⟩

/-- Quadratic form of an integral matrix. -/
def form (A : Matrix I I ℤ) (z : I → ℤ) : ℤ := ∑ i, ∑ j, z i * A i j * z j

/-- L8 uses only symmetry and signs of the sum. -/
theorem L8 (sym : ∀ i j, U i j + G i j = U j i + G j i)
    (full : ∀ i j, U i j + G i j = 1 ∨ U i j + G i j = -1) (z : I → ℤ) :
    (form U z) % 4 =
      (-form G z + (∑ i, z i)^2 + 2*(∑ i, if U i i + G i i = -1 then z i else 0)) % 4 := by
  let F (i j : I) := z i * U i j * z j + z i * G i j * z j - z i*z j
  have eq (i j : I) : F i j = (U i j + G i j - 1) * z i * z j := by unfold F; ring
  have h := twiceEntries F (fun i j => by rw [eq,eq,sym i j]; ring)
    (fun i j => by
      rw [eq]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rcases full i j with e|e <;> rw [e] <;> decide) univ
  have d : 4 ∣ ∑ i, (F i i - 2*(if U i i + G i i = -1 then z i else 0)) := by
    apply dvd_sum
    intro i _
    rw [eq]
    rcases full i i with e|e
    · simp [e]
    · obtain ⟨k,hk⟩ := evenQuad (z i)
      rw [e, if_pos rfl]
      exact ⟨-k-z i, by linarith⟩
  rw [sum_sub_distrib,← mul_sum] at d
  have v : (∑ i, ∑ j, F i j) = form U z + form G z - (∑ i, z i)^2 := by
    rw [sq, sum_mul]
    simp only [F, form, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [v] at h
  omega

variable {b t k : ℤ}

private theorem cardSquare4 (size : (Fintype.card I : ℤ) = 4*b - 2) :
    4 ∣ (Fintype.card I : ℤ) * Fintype.card I :=
  ⟨(2*b-1)^2, by rw [size]; ring⟩

/-- The first trace congruence needs the normalized total sum, but no weight. -/
theorem L3sum (size : (Fintype.card I : ℤ) = 4*b - 2) (eb : 2 ∣ b)
    (bal : ∀ i, ∑ j, U i j = 0) (norm : (∑ i, ∑ j, G i j) = t - 2*b*k)
    (sym : ∀ i j, U i j + G i j = U j i + G j i)
    (full : ∀ i j, U i j + G i j = 1 ∨ U i j + G i j = -1) :
    (trace U + trace G) % 4 = (t + 2) % 4 := by
  have h := twiceEntries (fun i j => U i j + G i j - 1)
    (fun i j => by dsimp only; rw [sym i j])
    (fun i j => by dsimp only; rcases full i j with e|e <;> rw [e] <;> decide) univ
  simp only [sum_sub_distrib, sum_add_distrib, bal, sum_const, card_univ,
    nsmul_eq_mul, mul_one, zero_add, norm] at h
  have kt : 4 ∣ 2*b*k := by
    obtain ⟨l,hl⟩ := eb
    exact ⟨l*k, by rw [hl]; ring⟩
  have := cardSquare4 size
  simp only [trace, diag_apply]
  omega

/-- Number of nonzero entries on the diagonal. -/
def diagCount (G : Matrix I I ℤ) : ℕ :=
  (univ.filter fun i => G i i ≠ 0).card

private theorem diagCountEq (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1) :
    (∑ i, G i i ^ 2) = (diagCount G : ℤ) := by
  unfold diagCount
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases h : G i i = 0
  · simp [h]
  · rw [if_pos h]
    have a : 0 < G i i ^ 2 := sq_pos_of_ne_zero h
    have c := compl i i
    have := sq_nonneg (U i i)
    omega

/-- The weight forces even t. It also fixes the trace of U modulo four. -/
theorem traceU (size : (Fintype.card I : ℤ) = 4*b - 2)
    (sym : ∀ i j, U i j = U j i) (bal : ∀ i, ∑ j, U i j = 0)
    (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1)
    (weight : (∑ i, ∑ j, G i j ^ 2) = 4*b^2 - t^2) :
    2 ∣ t ∧ trace U % 4 = (2 - (diagCount G : ℤ)) % 4 := by
  have total : (∑ i, ∑ j, U i j ^ 2) + (∑ i, ∑ j, G i j ^ 2) =
      (Fintype.card I : ℤ) * Fintype.card I := by
    simp only [← sum_add_distrib, compl, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [weight] at total
  have dia : (∑ i, U i i ^ 2) + (∑ i, G i i ^ 2) = (Fintype.card I : ℤ) := by
    simp only [← sum_add_distrib, compl, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [diagCountEq compl] at dia
  have parity : 2 ∣ ∑ i, ∑ j, (U i j ^ 2 - U i j) :=
    dvd_sum fun _ _ => dvd_sum fun _ _ => evenQuad _
  have h := twiceEntries (fun i j => U i j ^ 2 - U i j) (fun i j => by dsimp only; rw [sym i j])
    (fun i j => evenQuad _) univ
  simp only [sum_sub_distrib, bal, sub_zero] at parity h
  have := cardSquare4 size
  have et := evenQuad t
  have t2 : 2 ∣ t := by omega
  have t4 : 4 ∣ t^2 := by
    obtain ⟨l,hl⟩ := t2
    exact ⟨l^2, by rw [hl]; ring⟩
  simp only [trace, diag_apply]
  omega

/-- The entrywise complement equation over the integers implies signs. -/
theorem sumSign {u g : ℤ} (h : u^2 + g^2 = 1) :
    u + g = 1 ∨ u + g = -1 := by
  have a : u^2 ≤ 1 := by linarith [sq_nonneg g]
  have d : g^2 ≤ 1 := by linarith [sq_nonneg u]
  have ha : u = 0 ∨ u = 1 ∨ u = -1 := by
    have e : u ≤ 1 := by nlinarith
    have : -1 ≤ u := by nlinarith
    omega
  have hd : g = 0 ∨ g = 1 ∨ g = -1 := by
    have e : g ≤ 1 := by nlinarith
    have : -1 ≤ g := by nlinarith
    omega
  rcases ha with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> norm_num at *

/-- Both trace congruences, with the exact normalized sum and weight as inputs. -/
theorem L3 (size : (Fintype.card I : ℤ) = 4*b - 2) (eb : 2 ∣ b)
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0) (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1)
    (norm : (∑ i, ∑ j, G i j) = t - 2*b*k)
    (weight : (∑ i, ∑ j, G i j ^ 2) = 4*b^2 - t^2) :
    2 ∣ t ∧ (trace U + trace G) % 4 = (t + 2) % 4 ∧
      trace G % 4 = ((diagCount G : ℤ) + t) % 4 := by
  have h := L3sum size eb bal norm (fun i j => by rw [su i j,sg i j])
    (fun i j => sumSign (compl i j))
  obtain ⟨et,hu⟩ := traceU size su bal compl weight
  exact ⟨et,h,by omega⟩

end Pares
#print axioms Pares.L3
#print axioms Pares.L8
