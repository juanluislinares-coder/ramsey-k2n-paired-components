import Congruencias

/-! # The normalized total and weight follow from the paired Hadamard equations. -/
namespace Pares
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {b t : ℤ} {G : Matrix I I ℤ} {K : Matrix J J ℤ}
  {H : Matrix I J ℤ} {f : J → ℤ}

omit [DecidableEq I] [DecidableEq J] in
private theorem gramSum (A : Matrix I J ℤ) (v : J → ℤ) :
    (∑ i, (∑ j, A i j * v j)^2) =
      ∑ k, ∑ j, (∑ i, A i k * A i j) * v k * v j := by
  calc
    _ = ∑ i, ∑ k, ∑ j, (A i k * A i j) * v k * v j := by
      apply sum_congr rfl
      intro i _
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      simp only [sum_mul]

omit [DecidableEq J] in
private theorem rowNorm
    (rows : ∀ i j, (∑ l, H i l * H j l) = if i = j then 4*b else 0)
    (v : I → ℤ) :
    (∑ l, (∑ i, v i * H i l)^2) = 4*b * ∑ i, v i ^ 2 := by
  have h := gramSum Hᵀ v
  simp only [transpose_apply,rows] at h
  rw [show (∑ l, (∑ i, v i * H i l)^2) = ∑ l, (∑ i, H i l * v i)^2 by
       simp only [mul_comm], h, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  ring

omit [DecidableEq I] in
private theorem colNorm
    (cols : ∀ j l, (∑ i, H i j * H i l) =
      (if j = l then 4*b else 0) - 1 - f j * f l)
    (v : J → ℤ) :
    (∑ i, (∑ j, H i j * v j)^2) =
      4*b * (∑ j, v j ^ 2) - (∑ j, v j)^2 - (∑ j, f j * v j)^2 := by
  rw [gramSum, sq (∑ j, v j), sq (∑ j, f j * v j),
      sum_mul, sum_mul (f := fun j => f j * v j), mul_sum, ← sum_sub_distrib,
      ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have h : (∑ l, (if j = l then 4*b else 0) * v j * v l) = 4*b * v j ^ 2 := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    ring
  rw [← h, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [cols]
  ring

/-- The two displayed Gram identities are the row and column identities of
the Hadamard matrix whose rows are the rows of H, the ones and f.  We use
column equations for the symmetric K. -/
structure PairFrame (b t : ℤ) (G : Matrix I I ℤ) (K : Matrix J J ℤ)
    (H : Matrix I J ℤ) (f : J → ℤ) : Prop where
  size : (Fintype.card J : ℤ) = 4*b
  ksign : ∀ j l, K j l ^ 2 = 1
  fsign : ∀ j, f j ^ 2 = 1
  zero : ∀ l, ∑ j, K j l = 0
  eig : ∀ l, ∑ j, f j * K j l = 2*t*f l
  rows : ∀ i j, (∑ l, H i l * H j l) = if i = j then 4*b else 0
  cols : ∀ j l, (∑ i, H i j * H i l) =
    (if j = l then 4*b else 0) - 1 - f j * f l
  inter : ∀ i l, 2*(∑ j, G i j * H j l) = -(∑ j, H i j * K j l)

/-- A column of H computes a quadratic form of G even before sign switching. -/
theorem PairFrame.columnForm (a : PairFrame b t G K H f) (l : J) :
    (∑ i, ∑ j, H i l * (G i j * H j l)) = t - 2*b*K l l := by
  have h : 2 * (∑ i, ∑ j, H i l * (G i j * H j l)) =
      -(∑ i, ∑ j, (H i l * H i j) * K j l) := by
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc,← mul_sum]
    rw [mul_left_comm,a.inter, mul_neg]
  have p : (∑ i, ∑ j, (H i l * H i j) * K j l) =
      (∑ j, (if l = j then 4*b else 0) * K j l)
        - (∑ j, K j l) - f l * (∑ j, f j * K j l) := by
    rw [sum_comm, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, a.cols]
    ring
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, a.zero, a.eig] at p
  have e : f l * (2*t*f l) = 2*t := by
    calc
      _ = 2*t*(f l)^2 := by ring
      _ = _ := by rw [a.fsign,mul_one]
  rw [p,e] at h
  linarith

/-- A column of ones fixes the total sum of G. -/
theorem PairFrame.total (a : PairFrame b t G K H f) (l : J) (ones : ∀ i, H i l = 1) :
    (∑ i, ∑ j, G i j) = t - 2*b*K l l := by
  simpa only [ones,one_mul,mul_one] using a.columnForm l

/-- The weight formula uses no normalization of the columns. -/
theorem PairFrame.weight (a : PairFrame b t G K H f) (pos : 0 < b) :
    (∑ i, ∑ j, G i j ^ 2) = 4*b^2 - t^2 := by
  have c (l : J) : (∑ i, (∑ j, H i j * K j l)^2) = 4*(4*b^2 - t^2) := by
    rw [colNorm a.cols]
    simp only [a.ksign,sum_const,card_univ,nsmul_eq_mul,a.size,a.zero,a.eig]
    rw [mul_pow (2*t) (f l),a.fsign]
    ring
  have h : 4 * (4*b) * (∑ i, ∑ j, G i j ^ 2) = 4*b * (4*(4*b^2 - t^2)) := by
    calc
      _ = ∑ i, ∑ l, (∑ j, H i j * K j l)^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, ← rowNorm a.rows, mul_sum]
        apply sum_congr rfl
        intro l _
        have z := congrArg (fun x : ℤ => x^2) (a.inter i l)
        dsimp only at z
        linarith
      _ = _ := by
        rw [sum_comm]
        simp only [c,sum_const,card_univ,nsmul_eq_mul,a.size]
  apply mul_left_cancel₀ (show 4 * (4*b) ≠ 0 by omega)
  rw [h]
  ring


omit [DecidableEq I] in
/-- The extra sign row and the column Gram relation already force H f = 0. -/
private theorem extraRow (size : (Fintype.card J : ℤ) = 4*b)
    (fsign : ∀ j, f j ^ 2 = 1)
    (cols : ∀ j l, (∑ i, H i j * H i l) =
      (if j = l then 4*b else 0) - 1 - f j * f l) (i : I) :
    ∑ j, H i j * f j = 0 := by
  have h := colNorm cols f
  simp only [← sq,fsign,sum_const,card_univ,nsmul_eq_mul,size,mul_one] at h
  have q : (∑ j, H i j * f j)^2 ≤ (∑ i, (∑ j, H i j * f j)^2) :=
    single_le_sum (f := fun k => (∑ j, H k j * f j)^2) (fun k _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (∑ j, f j)]

omit [DecidableEq I] in
private theorem eigen (pos : 0 < b) (size : (Fintype.card J : ℤ) = 4*b)
    (ksym : ∀ l j, K l j = K j l)
    (fsign : ∀ j, f j ^ 2 = 1) (zero : ∀ l, ∑ j, K j l = 0)
    (cols : ∀ j l, (∑ i, H i j * H i l) =
      (if j = l then 4*b else 0) - 1 - f j * f l)
    (inter : ∀ i l, 2*(∑ j, G i j * H j l) = -(∑ j, H i j * K j l)) (c : J) :
    ∃ t : ℤ, ∀ l, ∑ j, f j * K j l = 2*t*f l := by
  let v (j : J) := ∑ k, K j k * f k
  have col (j : J) : (∑ k, f k * K k j) = v j := by
    apply sum_congr rfl
    intro k _
    rw [ksym k j, mul_comm]
  have sv : ∑ j, v j = 0 := by
    unfold v
    rw [sum_comm]
    simp only [← sum_mul, zero, zero_mul, sum_const_zero]
  have hv (i : I) : ∑ j, H i j * v j = 0 := by
    calc
      _ = ∑ k, (∑ j, H i j * K j k) * f k := by
        simp only [v, mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]
      _ = -(2 * ∑ k, (∑ j, G i j * H j k) * f k) := by
        rw [mul_sum,← sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        rw [← mul_assoc,inter,neg_mul,neg_neg]
      _ = 0 := by
        simp only [sum_mul,mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum,extraRow size fsign cols,mul_zero,sum_const_zero,neg_zero]
  have ker (j : J) : 4*b*v j = f j * ∑ k, f k * v k := by
    have hj : 0 =
        (∑ k, (if j = k then 4*b else 0) * v k) - ∑ k, v k -
        f j * (∑ k, f k * v k) := by
      calc
        0 = ∑ i, H i j * (∑ k, H i k * v k) := by simp [hv]
        _ = _ := by
          simp only [mul_sum]
          rw [sum_comm,← sum_sub_distrib,← sum_sub_distrib]
          apply sum_congr rfl
          intro k _
          simp only [← mul_assoc,← sum_mul,cols]
          ring
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,sv] at hj
    linarith
  have vc : 2 ∣ ∑ j, (f j * K j c - K j c) := by
    apply dvd_sum
    intro j _
    rw [← sub_one_mul]
    apply dvd_mul_of_dvd_left
    have a := sumSign (u := f j) (g := 0) (by simp [fsign])
    omega
  rw [sum_sub_distrib,col,zero,sub_zero] at vc
  obtain ⟨d,hd⟩ := vc
  have dot : (∑ k, f k * v k) = 4*b*(2*d*f c) := by
    calc
      _ = f c ^ 2 * ∑ k, f k * v k := by rw [fsign,one_mul]
      _ = _ := by rw [sq,mul_assoc,← ker,hd];ring
  refine ⟨d*f c,fun l => ?_⟩
  apply mul_left_cancel₀ (show 4*b ≠ 0 by omega)
  rw [col,ker,dot]
  ring


/-- The paired matrix equations produce the integral parameter t.
K and f have signs. The index c selects a coordinate of the sign vector f. -/
theorem frameExists (pos : 0 < b) (size : (Fintype.card J : ℤ) = 4*b)
    (ksym : ∀ l j, K l j = K j l) (ksign : ∀ j l, K j l ^ 2 = 1)
    (fsign : ∀ j, f j ^ 2 = 1) (zero : ∀ l, ∑ j, K j l = 0)
    (rows : ∀ i j, (∑ l, H i l * H j l) = if i = j then 4*b else 0)
    (cols : ∀ j l, (∑ i, H i j * H i l) =
      (if j = l then 4*b else 0) - 1 - f j * f l)
    (inter : ∀ i l, 2*(∑ j, G i j * H j l) = -(∑ j, H i j * K j l))
    (c : J) : ∃ t, PairFrame b t G K H f := by
  obtain ⟨t,he⟩ := eigen pos size ksym fsign zero cols inter c
  exact ⟨t,size,ksign,fsign,zero,he,rows,cols,inter⟩

/-- Both trace congruences from the paired matrix equations. -/
theorem PairFrame.traces {U : Matrix I I ℤ} (a : PairFrame b t G K H f)
    (pos : 0 < b) (eb : 2 ∣ b) (c : J) (ones : ∀ i, H i c = 1)
    (size : (Fintype.card I : ℤ) = 4*b - 2)
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0) (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1) :
    2 ∣ t ∧ (trace U + trace G) % 4 = (t + 2) % 4 ∧
      trace G % 4 = ((diagCount G : ℤ) + t) % 4 :=
  L3 size eb su sg bal compl (a.total c ones) (a.weight pos)

/-- A sign column suffices: conjugate G by the signs and leave U unchanged.
The diagonal entries of G are invariant. -/
theorem PairFrame.traces_sign {U : Matrix I I ℤ} (a : PairFrame b t G K H f)
    (pos : 0 < b) (eb : 2 ∣ b) (c : J) (sign : ∀ i, H i c ^ 2 = 1)
    (size : (Fintype.card I : ℤ) = 4*b - 2)
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0) (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1) :
    2 ∣ t ∧ (trace U + trace G) % 4 = (t + 2) % 4 ∧
      trace G % 4 = ((diagCount G : ℤ) + t) % 4 := by
  let S : Matrix I I ℤ := Matrix.of fun i j => H i c * (G i j * H j c)
  have ss (i j : I) : U i j + S i j = U j i + S j i := by
    simp only [S,of_apply,su i j,sg i j]
    ring
  have sc (i j : I) : U i j ^ 2 + S i j ^ 2 = 1 := by
    simp only [S,of_apply,mul_pow,sign,mul_one,one_mul,compl]
  have sd (i : I) : S i i = G i i := by
    calc
      _ = H i c ^ 2 * G i i := by simp only [S,of_apply]; ring
      _ = _ := by rw [sign,one_mul]
  have ts : trace S = trace G := by simp only [trace,diag_apply,sd]
  have st : (∑ i, ∑ j, S i j) = t - 2*b*K c c := a.columnForm c
  have h := L3sum size eb bal st ss (fun i j => sumSign (sc i j))
  rw [ts] at h
  obtain ⟨et,hu⟩ := traceU size su bal compl (a.weight pos)
  exact ⟨et,h,by omega⟩

/-- The missing row f is forced by the orthogonal sign rows of H and their
zero sums. The residual Gram matrix R has diagonal 1 and R² = 4bR. -/
theorem completeSigns (pos : 0 < b)
    (ni : (Fintype.card I : ℤ) = 4*b - 2) (nj : (Fintype.card J : ℤ) = 4*b)
    (hs : ∀ i j, H i j ^ 2 = 1) (bal : ∀ i, ∑ j, H i j = 0)
    (rows : ∀ i j, (∑ l, H i l * H j l) = if i = j then 4*b else 0)
    (c : J) : ∃ f : J → ℤ, (∀ j, f j ^ 2 = 1) ∧
      ∀ j l, (∑ i, H i j * H i l) = (if j = l then 4*b else 0) - 1 - f j * f l := by
  let R (j l : J) := (if j = l then 4*b else 0) - 1 - ∑ i, H i j * H i l
  have diagR (j : J) : R j j = 1 := by
    simp only [R,if_true,← sq,hs,sum_const,card_univ,nsmul_eq_mul,mul_one,ni]
    ring
  have nz (j l : J) : R j l ≠ 0 := by
    have d : 2 ∣ ∑ i, (H i j * H i l - 1) := by
      apply dvd_sum
      intro i _
      have a := sumSign (u := H i j * H i l) (g := 0) (by simp [mul_pow,hs])
      omega
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,ni] at d
    unfold R
    split <;> omega
  have s (j : J) : ∑ l, R j l = 0 := by
    unfold R
    rw [sum_sub_distrib,sum_sub_distrib,sum_comm (f := fun l i => H i j * H i l)]
    simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one,
      nj,← mul_sum,bal,mul_zero,sub_self]
  have h (j : J) (i : I) : ∑ l, R j l * H i l = 0 := by
    unfold R
    simp only [sub_mul,sum_mul,sum_sub_distrib,one_mul,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,if_true,bal,sub_zero]
    rw [sum_comm]
    simp only [mul_assoc,← mul_sum,rows,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    ring
  have gram (j k : J) : ∑ l, R j l * R k l = 4*b*R j k := by
    change (∑ l, R j l * ((if k = l then 4*b else 0) - 1 - ∑ i, H i k * H i l)) = _
    simp only [mul_sub,mul_sum,sum_sub_distrib,mul_one,mul_ite,mul_zero,
      sum_ite_eq,mem_univ,if_true,s,sub_zero]
    rw [sum_comm]
    have e (i : I) : ∑ l, R j l * (H i k * H i l) = 0 := by
      simp only [mul_left_comm (R j _) (H i k),← mul_sum,h,mul_zero]
    simp only [e,sum_const_zero]
    ring
  have e (j : J) : ∑ l, (R j l - R j c * R c l)^2 = 4*b * (1 - R j c ^ 2) := by
    calc
      _ = ∑ l, (R j l * R j l - (2 * R j c) * (R j l * R c l) +
            R j c ^ 2 * (R c l * R c l)) := by
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,gram,gram,gram,diagR,diagR]
        ring
  have sg (j : J) : R j c ^ 2 = 1 := by
    have p : 0 ≤ ∑ l, (R j l - R j c * R c l)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [e] at p
    have q := nonneg_of_mul_nonneg_right p (show 0 < 4*b by omega)
    have := sq_pos_of_ne_zero (nz j c)
    omega
  refine ⟨fun j => R j c,sg,fun j l => ?_⟩
  have z : (R j l - R j c * R c l)^2 ≤ ∑ k, (R j k - R j c * R c k)^2 :=
    single_le_sum (f := fun k => (R j k - R j c * R c k)^2)
      (fun _ _ => sq_nonneg _) (mem_univ l)
  rw [e,sg,sub_self,mul_zero] at z
  have eq : R j l = R j c * R c l := by nlinarith
  have sym : R c l = R l c := by
    unfold R
    simp only [eq_comm (a := c) (b := l)]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [sym] at eq
  change _ = (if j = l then 4*b else 0) - 1 - R j c * R l c
  rw [← eq]
  unfold R
  ring

/-- Unified form: the sign matrices H,K and the complementary pair U,G give
the Hadamard completion, the parameter t, the weight and the congruences. -/
theorem L3fromH {U : Matrix I I ℤ} (pos : 0 < b) (eb : 2 ∣ b)
    (ni : (Fintype.card I : ℤ) = 4*b - 2) (nj : (Fintype.card J : ℤ) = 4*b)
    (hs : ∀ i j, H i j ^ 2 = 1) (hb : ∀ i, ∑ j, H i j = 0)
    (rows : ∀ i j, (∑ l, H i l * H j l) = if i = j then 4*b else 0)
    (ksym : ∀ l j, K l j = K j l) (ksign : ∀ j l, K j l ^ 2 = 1)
    (zero : ∀ l, ∑ j, K j l = 0)
    (inter : ∀ i l, 2*(∑ j, G i j * H j l) = -(∑ j, H i j * K j l))
    (su : ∀ i j, U i j = U j i) (sg : ∀ i j, G i j = G j i)
    (bal : ∀ i, ∑ j, U i j = 0) (compl : ∀ i j, U i j ^ 2 + G i j ^ 2 = 1) :
    ∃ (f : J → ℤ) (t : ℤ), PairFrame b t G K H f ∧
      (∑ i, ∑ j, G i j ^ 2) = 4*b^2 - t^2 ∧
      2 ∣ t ∧ (trace U + trace G) % 4 = (t + 2) % 4 ∧
      trace G % 4 = ((diagCount G : ℤ) + t) % 4 := by
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨f,fsign,cols⟩ := completeSigns pos ni nj hs hb rows c
  obtain ⟨t,a⟩ := frameExists pos nj ksym ksign fsign zero rows cols inter c
  exact ⟨f,t,a,a.weight pos,a.traces_sign pos eb c (fun i => hs i c) ni su sg bal compl⟩

end Pares
#print axioms Pares.L3fromH
#print axioms Pares.completeSigns
#print axioms Pares.PairFrame.traces_sign
#print axioms Pares.frameExists
#print axioms Pares.PairFrame.traces
#print axioms Pares.PairFrame.total
#print axioms Pares.PairFrame.weight
