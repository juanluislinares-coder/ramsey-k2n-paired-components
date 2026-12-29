import Congruencias
import Mathlib.Tactic.LinearCombination

/-! # Diagonal anticommutators on complementary supports.
The graph here is the support of A, distinct from the Gram graph of U. -/
namespace Pares
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I]
  {A D U G : Matrix I I ℤ} {p q : ℤ} {α δ : I → ℤ}

/-- An edge of the support forces the diagonal labels to coincide. -/
theorem supportEdge (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    {i j : I} (nz : A i j ≠ 0) : α i = α j := by
  have comm : A * diagonal (fun i => 2 * α i) = diagonal (fun i => 2 * α i) * A := by
    rw [← anti, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc A A U,
      Matrix.mul_assoc U A A, Matrix.mul_assoc A U A, sq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_comm]
  have e := congrArg (fun M => M i j) comm
  dsimp only at e
  rw [mul_diagonal, diagonal_mul, mul_comm (A i j)] at e
  have := mul_right_cancel₀ nz e
  omega

/-- Undirected support, without loops. -/
def supportGraph (A : Matrix I I ℤ) (sym : ∀ i j, A i j = A j i) : SimpleGraph I where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := fun i j h => ⟨h.1.symm,by rw [sym j i];exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Thus α is constant on each component of the support of A. -/
theorem supportLabel (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sym : ∀ i j, A i j = A j i) :
    ∃ label : (supportGraph A sym).ConnectedComponent → ℤ,
      ∀ i, label ((supportGraph A sym).connectedComponentMk i) = α i := by
  have walk {i j : I} (w : (supportGraph A sym).Walk i j) : α i = α j := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (supportEdge sq anti h.2).trans ih
  exact ⟨SimpleGraph.ConnectedComponent.lift α (fun _ _ w _ => walk w),fun _ => rfl⟩

private theorem supportWeight (sq : A * A = p • (1 : Matrix I I ℤ))
    (sym : ∀ i j, A i j = A j i) (i : I) :
    ∑ j, A i j ^ 2 = p := by
  have e := congrArg (fun M => M i i) sq
  simp only [Matrix.mul_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one] at e
  rw [← e]
  apply sum_congr rfl
  intro j _
  rw [sym j i, pow_two]

/-- Any two rows of D meet if 2q exceeds the order. -/
theorem commonColumn (sq : D * D = q • (1 : Matrix I I ℤ))
    (sym : ∀ i j, D i j = D j i) (comp : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (dense : (Fintype.card I : ℤ) < 2*q) (i j : I) :
    ∃ k, D i k ≠ 0 ∧ D j k ≠ 0 := by
  by_contra! h
  have le : (∑ k, (D i k ^ 2 + D j k ^ 2)) ≤ ∑ _ : I, (1:ℤ) := by
    apply sum_le_sum
    intro k _
    by_cases z : D i k = 0
    · rw [z]
      linarith [comp j k, sq_nonneg (A j k)]
    · rw [h k z]
      linarith [comp i k, sq_nonneg (A i k)]
  rw [sum_add_distrib, supportWeight sq sym, supportWeight sq sym, sum_const,
    card_univ, nsmul_eq_mul, mul_one] at le
  omega

/-- The diagonal on the D side is constant globally. -/
theorem deltaConstant (sq : D * D = q • (1 : Matrix I I ℤ))
    (anti : D * G + G * D = diagonal (fun i => 2 * δ i))
    (sym : ∀ i j, D i j = D j i) (comp : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (dense : (Fintype.card I : ℤ) < 2*q) (i j : I) : δ i = δ j := by
  obtain ⟨k,hi,hj⟩ := commonColumn sq sym comp dense i j
  exact (supportEdge sq anti hi).trans (supportEdge sq anti hj).symm

/-- Balance of U forces the total of the A labels to vanish. -/
theorem alphaTotal (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sym : ∀ i j, U i j = U j i) (bal : ∀ i, ∑ j, U i j = 0) :
    ∑ i, α i = 0 := by
  have right : (∑ i, ∑ j, (A * U) i j) = 0 := by
    apply sum_eq_zero
    intro i _
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,bal,mul_zero,sum_const_zero]
  have left : (∑ i, ∑ j, (U * A) i j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    have col (k : I) : ∑ i, U i k = 0 := by
      rw [← bal k]
      exact sum_congr rfl (fun i _ => sym _ _)
    simp only [← sum_mul,col,zero_mul,sum_const_zero]
  have h := congrArg (fun M => ∑ i, ∑ j, M i j) anti
  simp only [add_apply,sum_add_distrib,right,left,diagonal_apply,sum_ite_eq,
    mem_univ,if_true,← mul_sum] at h
  omega

/-- Group the total by the support components, counting each label with its
component cardinality. -/
theorem alphaBalance (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sa : ∀ i j, A i j = A j i) (su : ∀ i j, U i j = U j i)
    (bal : ∀ i, ∑ j, U i j = 0)
    [Fintype (supportGraph A sa).ConnectedComponent]
    [DecidableEq (supportGraph A sa).ConnectedComponent] :
    ∃ label : (supportGraph A sa).ConnectedComponent → ℤ,
      (∀ i, label ((supportGraph A sa).connectedComponentMk i) = α i) ∧
      (∑ C, ((univ.filter fun i => (supportGraph A sa).connectedComponentMk i = C).card : ℤ)
        * label C) = 0 := by
  obtain ⟨label,h⟩ := supportLabel sq anti sa
  refine ⟨label,h,?_⟩
  rw [← alphaTotal anti su bal,
    ← sum_fiberwise univ (supportGraph A sa).connectedComponentMk α]
  apply sum_congr rfl
  intro C _
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [← (mem_filter.mp hi).2,h]

private theorem labelDot (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sa : ∀ i j, A i j = A j i) (su : ∀ i j, U i j = U j i) (i : I) :
    ∑ j, A i j * U i j = α i := by
  have h := congrArg (fun M => M i i) anti
  simp only [add_apply,Matrix.mul_apply,diagonal_apply_eq] at h
  have e : (∑ j, A i j * U j i) = ∑ j, A i j * U i j := by
    apply sum_congr rfl
    intro j _
    rw [su i j]
  have f : (∑ j, U i j * A j i) = ∑ j, A i j * U i j := by
    apply sum_congr rfl
    intro j _
    rw [sa i j,mul_comm]
  rw [e,f] at h
  omega

private theorem parityEntry (a d u g : ℤ) (ad : a^2+d^2=1) (ug : u^2+g^2=1) :
    2 ∣ (a*u + d*g - 1 + a^2 + u) := by
  have da : 2 ∣ a + d - 1 := by have := sumSign ad;omega
  have gu : 2 ∣ u + g - 1 := by have := sumSign ug;omega
  have aa : 2 ∣ a^2 - a := by
    rcases Int.even_or_odd a with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨2*k*k-k,by rw [h];ring⟩
    · exact ⟨2*k*k+k,by rw [h];ring⟩
  obtain ⟨k,hk⟩ := da
  obtain ⟨l,hl⟩ := gu
  obtain ⟨m,hm⟩ := aa
  exact ⟨k*g+(1-a)*l+m+a*u,by linear_combination g * hk + (1-a) * hl + hm⟩

/-- Complementary supports on both sides force αᵢ + δᵢ ≡ p (mod 2). -/
theorem labelParity (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (anti' : D * G + G * D = diagonal (fun i => 2 * δ i))
    (sa : ∀ i j, A i j = A j i) (sd : ∀ i j, D i j = D j i)
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0) (even : 2 ∣ (Fintype.card I : ℤ))
    (ad : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (ug : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1) (i : I) :
    (α i + δ i) % 2 = p % 2 := by
  have h : 2 ∣ ∑ j, (A i j * U i j + D i j * G i j - 1 + A i j ^ 2 + U i j) :=
    dvd_sum fun j _ => parityEntry _ _ _ _ (ad i j) (ug i j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    labelDot anti sa su,labelDot anti' sd sg,supportWeight sq sa,bal] at h
  omega

/-- Principal submatrix on an index set. -/
abbrev principalOn (M : Matrix I I ℤ) (S : Finset I) : Matrix S S ℤ :=
  M.submatrix (fun i => i.val) (fun j => j.val)

/-- The original equations descend to each support component. U itself need
not be block diagonal. Only the factors A are used to cut the two products. -/
theorem supportRestriction (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sym : ∀ i j, A i j = A j i) (C : (supportGraph A sym).ConnectedComponent)
    (S : Finset I) (hs : ∀ i, i ∈ S ↔ (supportGraph A sym).connectedComponentMk i = C) :
    ∃ a : ℤ, (∀ i ∈ S, α i = a) ∧
      principalOn A S * principalOn A S = p • (1 : Matrix S S ℤ) ∧
      principalOn A S * principalOn U S + principalOn U S * principalOn A S =
        (2*a) • (1 : Matrix S S ℤ) := by
  obtain ⟨label,hl⟩ := supportLabel sq anti sym
  have hc (i : I) (hi : i ∈ S) : α i = label C := by rw [← hl, (hs i).mp hi]
  have z (i : S) (k : I) (hk : k ∉ S) : A i k = 0 := by
    by_contra nz
    have ne : (i:I) ≠ k := fun eq => hk (eq ▸ i.property)
    have adj : (supportGraph A sym).Adj i k := ⟨ne,nz⟩
    have eq := SimpleGraph.ConnectedComponent.sound adj.reachable
    exact hk ((hs k).mpr (eq.symm.trans ((hs i).mp i.property)))
  have left (B : Matrix I I ℤ) (i j : S) :
      (principalOn A S * principalOn B S) i j = (A * B) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← sum_subset (subset_univ S)
      (fun k _ hk => show A i k * B k j = 0 by rw [z i k hk,zero_mul]),← sum_coe_sort S]
    rfl
  have right (B : Matrix I I ℤ) (i j : S) :
      (principalOn B S * principalOn A S) i j = (B * A) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← sum_subset (subset_univ S)
      (fun k _ hk => show B i k * A k j = 0 by rw [sym k j,z j k hk,mul_zero]),
      ← sum_coe_sort S]
    rfl
  refine ⟨label C,hc,?_,?_⟩
  · ext i j
    rw [left,sq]
    simp only [smul_apply,one_apply,Subtype.val_inj]
  · ext i j
    rw [add_apply,left,right,← add_apply,anti]
    simp only [diagonal_apply,smul_apply,one_apply,Subtype.val_inj,hc i i.property,
      smul_eq_mul,mul_ite,mul_one,mul_zero]

/-- Symmetry makes the diagonal entries twice the row inner products.
Only the off-diagonal zeros have to be assumed. -/
theorem diagonalFromRows (sa : ∀ i j, A i j = A j i) (su : ∀ i j, U i j = U j i)
    (off : ∀ i j, i ≠ j → (A * U + U * A) i j = 0) :
    A * U + U * A = diagonal (fun i => 2 * ∑ j, A i j * U i j) := by
  ext i k
  by_cases e : i = k
  · subst k
    rw [add_apply,Matrix.mul_apply,Matrix.mul_apply,diagonal_apply_eq,two_mul,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [sa j i,su j i,mul_comm (U i j)]
  · rw [off i k e,diagonal_apply_ne _ e]

/-- Each support component must contain at least p positions. -/
theorem supportSize (sq : A * A = p • (1 : Matrix I I ℤ))
    (sym : ∀ i j, A i j = A j i) (comp : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (C : (supportGraph A sym).ConnectedComponent)
    (S : Finset I) (hs : ∀ i, i ∈ S ↔ (supportGraph A sym).connectedComponentMk i = C) :
    p ≤ (S.card : ℤ) := by
  obtain ⟨i,hi⟩ := C.exists_rep
  have z (k : I) (hk : k ∉ S) : A i k = 0 := by
    by_contra nz
    have ne : i ≠ k := fun eq => hk (eq ▸ (hs i).mpr hi)
    have adj : (supportGraph A sym).Adj i k := ⟨ne,nz⟩
    exact hk ((hs k).mpr ((SimpleGraph.ConnectedComponent.sound adj.reachable).symm.trans hi))
  calc
    p = ∑ k ∈ S, A i k ^ 2 := by
      rw [← supportWeight sq sym i]
      exact (sum_subset (subset_univ S) (fun k _ hk => by simp [z k hk])).symm
    _ ≤ ∑ _ ∈ S, (1 : ℤ) := sum_le_sum (fun k _ => by linarith [comp i k,sq_nonneg (D i k)])
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

/-- For x < b, p ≥ b and hence n < 4p. At most three support components fit. -/
theorem atMostThree (sq : A * A = p • (1 : Matrix I I ℤ))
    (sym : ∀ i j, A i j = A j i) (comp : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (small : (Fintype.card I : ℤ) < 4*p)
    [Fintype (supportGraph A sym).ConnectedComponent] :
    Fintype.card (supportGraph A sym).ConnectedComponent ≤ 3 := by
  classical
  let f := (supportGraph A sym).connectedComponentMk
  have h : (∑ _ : (supportGraph A sym).ConnectedComponent, p) ≤
      ∑ C, ∑ i ∈ univ.filter (fun i => f i = C), (1 : ℤ) := by
    apply sum_le_sum
    intro C _
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact supportSize sq sym comp C _ (fun i => by simp [f])
  rw [sum_fiberwise univ f (fun _ => (1:ℤ)),sum_const,sum_const,card_univ,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  by_contra! bad
  have le : (4 : ℤ) ≤ Fintype.card (supportGraph A sym).ConnectedComponent := by omega
  exact (not_le.mpr small) ((mul_le_mul_of_nonneg_right le (show 0 ≤ p by omega)).trans h)

/-- The global trace identity needs no choice of representatives. -/
theorem weightedTrace (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i)) :
    p * U.trace = ∑ i, α i * A i i := by
  have h := congrArg (fun B => (A * B).trace) anti
  change (A * (A * U + U * A)).trace = (A * diagonal (fun i => 2 * α i)).trace at h
  rw [Matrix.mul_add,trace_add,trace_mul_cycle' A U A,← Matrix.mul_assoc,
    sq,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul] at h
  have e : (A * diagonal (fun i => 2 * α i)).trace = 2 * ∑ i, α i * A i i := by
    rw [trace,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [diag_apply,mul_diagonal]
    ring
  rw [e] at h
  omega

/-- If tr U is nonzero, at least one label must be nonzero. -/
theorem nonzeroLabel (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (hp : p ≠ 0) (hu : U.trace ≠ 0) : ∃ i, α i ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hp hu
  rw [weightedTrace sq anti]
  simp [h]

/-- The endpoint x = b forces αᵢ = δ on every component. Its balance is
incompatible with a nonzero trace. -/
theorem strictEndpoint {b x d : ℤ} (sq : A * A = p • (1 : Matrix I I ℤ))
    (anti : A * U + U * A = diagonal (fun i => 2 * α i))
    (sym : ∀ i j, U i j = U j i) (bal : ∀ i, ∑ j, U i j = 0)
    (bound : ∀ i, |α i - d| ≤ b - x) (hp : p ≠ 0) (hu : U.trace ≠ 0) : x < b := by
  obtain ⟨i,hi⟩ := nonzeroLabel sq anti hp hu
  by_contra! h
  have eq (j : I) : α j = d := by
    have t := abs_nonpos_iff.mp ((bound j).trans (show b - x ≤ 0 by omega))
    exact sub_eq_zero.mp t
  have total := alphaTotal anti sym bal
  simp only [eq,sum_const,card_univ,nsmul_eq_mul] at total
  have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  have := (mul_eq_zero.mp total).resolve_left (by omega)
  exact hi ((eq i).trans this)

/-- Combined reduction at a = 2b − 1. The size and sign bounds are imposed
on the entries of the two original anticommutators. In the nonzero-trace
branch the bound x < b and the limit of three components are consequences. -/
theorem reduceBlocks {b x : ℤ} (hb : 2 ≤ b) (hx : 0 < x)
    (size : (Fintype.card I : ℤ) = 4*b - 2)
    (sa : ∀ i j, A i j = A j i) (sd : ∀ i j, D i j = D j i)
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0)
    (ad : ∀ i j, A i j ^ 2 + D i j ^ 2 = 1)
    (ug : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1)
    (sq : A * A = (2*b-1-x) • (1 : Matrix I I ℤ))
    (sq' : D * D = (2*b-1+x) • (1 : Matrix I I ℤ))
    (off : ∀ i j, i ≠ j → (A * U + U * A) i j = 0)
    (off' : ∀ i j, i ≠ j → (D * G + G * D) i j = 0)
    (plus : ∀ i, |(A * U + U * A) i i + (D * G + G * D) i i| ≤ 2*(b-1))
    (minus : ∀ i, |(A * U + U * A) i i - (D * G + G * D) i i| ≤ 2*(b-x)) :
    ∃ (α : I → ℤ) (d : ℤ),
      A * U + U * A = diagonal (fun i => 2 * α i) ∧
      D * G + G * D = (2*d) • (1 : Matrix I I ℤ) ∧
      (∃ label : (supportGraph A sa).ConnectedComponent → ℤ,
        ∀ i, label ((supportGraph A sa).connectedComponentMk i) = α i) ∧
      (∑ i, α i) = 0 ∧
      (∀ i, (α i + d) % 2 = (2*b-1-x) % 2 ∧
        |α i + d| ≤ b-1 ∧ |α i - d| ≤ b-x) ∧
      x ≤ b ∧
      (U.trace ≠ 0 → x < b ∧ (∃ i, α i ≠ 0) ∧
        Nat.card (supportGraph A sa).ConnectedComponent ≤ 3) := by
  classical
  let α (i : I) := ∑ j, A i j * U i j
  let δ (i : I) := ∑ j, D i j * G i j
  have a : A * U + U * A = diagonal (fun i => 2 * α i) := diagonalFromRows sa su off
  have g : D * G + G * D = diagonal (fun i => 2 * δ i) := diagonalFromRows sd sg off'
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have const (i : I) : δ i = δ c := deltaConstant sq' g sd ad (by omega) i c
  have gd : D * G + G * D = (2*δ c) • (1 : Matrix I I ℤ) := by
    rw [g,smul_one_eq_diagonal]
    congr 1
    funext i
    rw [const]
  have bounds (i : I) : (α i + δ c) % 2 = (2*b-1-x) % 2 ∧
      |α i + δ c| ≤ b-1 ∧ |α i - δ c| ≤ b-x := by
    have h := labelParity sq a g sa sd su sg bal (by omega) ad ug i
    have u := plus i
    have v := minus i
    rw [const] at h
    rw [a,g,diagonal_apply_eq,diagonal_apply_eq,const,abs_le] at u v
    rw [abs_le,abs_le]
    omega
  have le : x ≤ b := by
    have := (abs_nonneg _).trans (bounds c).2.2
    omega
  refine ⟨α,δ c,a,gd,supportLabel sq a sa,alphaTotal a su bal,bounds,le,?_⟩
  intro tr
  have hp : 2*b-1-x ≠ 0 := by omega
  have strict := strictEndpoint sq a su bal (fun i => (bounds i).2.2) hp tr
  refine ⟨strict,nonzeroLabel sq a hp tr,?_⟩
  letI := Fintype.ofFinite (supportGraph A sa).ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  exact atMostThree sq sa ad (by omega)

end Pares
#print axioms Pares.reduceBlocks
#print axioms Pares.atMostThree
#print axioms Pares.weightedTrace
#print axioms Pares.strictEndpoint
#print axioms Pares.supportRestriction
#print axioms Pares.diagonalFromRows
#print axioms Pares.supportLabel
#print axioms Pares.deltaConstant
#print axioms Pares.alphaBalance
#print axioms Pares.labelParity
