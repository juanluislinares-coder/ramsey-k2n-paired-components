import Polinomio
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank
import Divisibilidad
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring

/-! # W. Parity after reducing a characteristic polynomial modulo a prime

Only the integer coefficients of the original polynomial and the unmatched
integer root are reduced. No reduction map from a characteristic-zero field
to a positive-characteristic field is used.
-/
namespace Pares
open Matrix Polynomial

variable {K E I : Type} [Field K] [Field E] [CharZero E] [Fintype I] [DecidableEq I]

/-- On a λ-eigenspace the operator DG - δI equals λD - δI.
It maps to the opposite eigenspace and is injective unless q λ² = δ². -/
theorem W_inject {D G : Matrix I I K} {q δ r : K}
    (sq : D * D = q • (1 : Matrix I I K))
    (anti : D * G + G * D = (2*δ) • (1 : Matrix I I K))
    (ne : q*r^2 ≠ δ^2) :
    Module.finrank K (Module.End.eigenspace G.mulVecLin r) ≤
    Module.finrank K (Module.End.eigenspace G.mulVecLin (-r)) := by
  let S := r • D.mulVecLin - δ • (LinearMap.id : (I → K) →ₗ[K] (I → K))
  have send : ∀ x ∈ Module.End.eigenspace G.mulVecLin r, S x ∈ Module.End.eigenspace G.mulVecLin (-r) := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff,mulVecLin_apply] at hx ⊢
    change G *ᵥ (r • (D *ᵥ x) - δ • x) = -r • (r • (D *ᵥ x) - δ • x)
    have e := congrArg (fun M : Matrix I I K => M *ᵥ x) anti
    dsimp only at e
    rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hx,mulVec_smul,smul_mulVec,one_mulVec] at e
    rw [mulVec_sub,mulVec_smul,mulVec_smul,hx,eq_sub_of_add_eq' e]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply LinearMap.finrank_le_finrank_of_injective (f := S.restrict send)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have e : r • (D *ᵥ x.val) - δ • x.val = 0 := congrArg Subtype.val hx
  have e₁ := sub_eq_zero.mp e
  have e₂ := congrArg (fun v : I → K => D *ᵥ v) e₁
  dsimp only at e₂
  rw [mulVec_smul,mulVec_smul,mulVec_mulVec,sq,smul_mulVec,one_mulVec] at e₂
  have e₃ := congrArg (fun v : I → K => r • v) e₂
  dsimp only at e₃
  rw [smul_comm r δ,e₁,smul_smul,smul_smul,smul_smul,← pow_two,← pow_two,mul_comm _ q] at e₃
  have h : (q*r^2-δ^2) • x.val = 0 := by rw [sub_smul,e₃,sub_self]
  exact Subtype.ext ((smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))

theorem W_pair {D G : Matrix I I K} {q δ r : K}
    (sq : D * D = q • (1 : Matrix I I K))
    (anti : D * G + G * D = (2*δ) • (1 : Matrix I I K))
    (ne : q*r^2 ≠ δ^2) :
    Module.finrank K (Module.End.eigenspace G.mulVecLin r) =
    Module.finrank K (Module.End.eigenspace G.mulVecLin (-r)) := by
  have nr : q*(-r)^2 ≠ δ^2 := by simpa using ne
  have lower := W_inject sq anti nr
  rw [neg_neg] at lower
  exact le_antisymm (W_inject sq anti ne) lower

/-- Remove pairs of opposite roots. Any nonempty remainder consists of
copies of a single exceptional value. The sum is unchanged by pair removal. -/
theorem W_peel [DecidableEq E] (L : Multiset E) {q δ : E} (hq : q ≠ 0)
    (even : Even L.card) (zero : 0 ∈ L → δ = 0)
    (pair : ∀ r, q*r^2 ≠ δ^2 → L.count r = L.count (-r))
    (trace : ∃ n : ℤ, L.sum = (n : E))
    (integer : ∀ r ∈ L, ∀ (m : ℕ) (n : ℤ), m ≠ 0 →
      (m : E) * r = (n : E) → ∃ g : ℤ, r = (g : E)) :
    ∃ (F : E[X]) (g : ℤ) (k : ℕ), (L.map (fun r => X - C r)).prod =
      expand E 2 F * (X - C (g : E)) ^ (k+k) := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    by_cases pairs : ∃ r ∈ L, -r ∈ L ∧ -r ≠ r
    · obtain ⟨r,hr,hn,ne⟩ := pairs
      have hm : -r ∈ L.erase r := by
        rw [← Multiset.count_pos,Multiset.count_erase_of_ne ne,Multiset.count_pos]
        exact hn
      let M := (L.erase r).erase (-r)
      have lt : M < L := lt_trans (Multiset.erase_lt.mpr hm) (Multiset.erase_lt.mpr hr)
      have eq : L = r ::ₘ (-r) ::ₘ M := by
        unfold M
        rw [Multiset.cons_erase hm,Multiset.cons_erase hr]
      have sub := Multiset.subset_of_le lt.le
      rw [eq,Multiset.card_cons,Multiset.card_cons,Nat.even_iff] at even
      have pe : ∀ v, q*v^2 ≠ δ^2 → M.count v = M.count (-v) := by
        intro v hv
        have a := pair v hv
        rw [eq] at a
        simp only [Multiset.count_cons,neg_neg,neg_eq_iff_eq_neg] at a
        omega
      have tr : ∃ n : ℤ, M.sum = (n : E) := by
        rw [eq,Multiset.sum_cons,Multiset.sum_cons,add_neg_cancel_left] at trace
        exact trace
      obtain ⟨F,g,k,h⟩ := ih M lt (by rw [Nat.even_iff]; omega)
        (fun m => zero (sub m)) pe tr (fun a ha => integer a (sub ha))
      refine ⟨(X - C r ^ 2) * F,g,k,?_⟩
      rw [eq,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,h]
      simp only [map_neg,map_mul,map_sub,map_pow,expand_X,expand_C]
      ring
    by_cases empty : L = 0
    · exact ⟨1,0,0,by simp [empty]⟩
    have exc : ∀ x ∈ L, q*x^2 = δ^2 := by
      intro x hx
      by_cases h : x = 0
      · subst x
        rw [zero hx]
        simp
      by_contra e
      have opp : -x ∈ L := by
        rw [← Multiset.count_pos,← pair x e,Multiset.count_pos]
        exact hx
      apply pairs
      refine ⟨x,hx,opp,?_⟩
      intro b
      have a : 2*x = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp b
      exact h ((mul_eq_zero.mp a).resolve_left two_ne_zero)
    obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero empty
    have all : L = Multiset.replicate L.card r := by
      apply Multiset.eq_replicate_card.mpr
      intro v hv
      have sq := mul_left_cancel₀ hq ((exc v hv).trans (exc r hr).symm)
      rcases eq_or_eq_neg_of_sq_eq_sq v r sq with h|h
      · exact h
      · subst v
        exact by_contradiction (fun e => pairs ⟨r,hr,hv,e⟩)
    obtain ⟨n,ht⟩ := trace
    have scalar : (L.card : E) * r = (n : E) := by
      conv_lhs => rw [← nsmul_eq_mul,← Multiset.sum_replicate,← all]
      exact ht
    obtain ⟨g,hg⟩ := integer r hr L.card n (by simpa using empty) scalar
    obtain ⟨k,hk⟩ := even
    refine ⟨1,g,k,?_⟩
    conv_lhs => rw [all,hk,hg]
    simp

/-- An eigenvalue of an integral matrix that is a rational number must
already be an integer. Clear the denominator and use the integral kernel. -/
theorem W_integer (G : Matrix I I ℤ) (r : E)
    (hr : r ∈ (G.map (Int.castRingHom E)).charpoly.roots) (m : ℕ) (n : ℤ)
    (hm : m ≠ 0) (eq : (m : E) * r = (n : E)) : ∃ g : ℤ, r = (g : E) := by
  have e : (G.map (Int.castRingHom E)).charpoly.eval r = 0 := isRoot_of_mem_roots hr
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at e
  let B := n • (1 : Matrix I I ℤ) - (m : ℤ) • G
  have det : B.det = 0 := by
    apply Int.cast_injective (α := E)
    rw [Int.cast_zero]
    change Int.castRingHom E B.det = 0
    unfold B
    rw [RingHom.map_det,map_sub,map_zsmul,map_zsmul,map_one,
      ← Int.cast_smul_eq_zsmul E,← Int.cast_smul_eq_zsmul E,Int.cast_natCast,← eq,
      SemigroupAction.mul_smul,← smul_sub,det_smul,RingHom.mapMatrix_apply,e,mul_zero]
  obtain ⟨v,hv,h⟩ := exists_mulVec_eq_zero_iff.mpr det
  unfold B at h
  rw [sub_mulVec,sub_eq_zero,smul_mulVec,one_mulVec,smul_mulVec] at h
  obtain ⟨g,hg⟩ := eigenDivides G hv h.symm
  refine ⟨g,?_⟩
  apply mul_left_cancel₀ (show (m : E) ≠ 0 from Nat.cast_ne_zero.mpr hm)
  rw [eq,hg,Int.cast_mul,Int.cast_natCast]

/-- All odd coefficients vanish before reduction, so the first surviving
coefficient after reduction has even index, even if earlier ones disappear. -/
theorem evenReduction (P : ℤ[X]) (F : E[X])
    (h : P.map (Int.castRingHom E) = expand E 2 F) :
    Even (rootMultiplicity (0 : K) (P.map (Int.castRingHom K))) := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  by_cases zero : P.map (Int.castRingHom K) = 0
  · rw [zero,natTrailingDegree_zero]
    exact ⟨0,rfl⟩
  let n := (P.map (Int.castRingHom K)).natTrailingDegree
  apply even_iff_two_dvd.mpr
  by_contra odd
  have ne : (P.map (Int.castRingHom K)).coeff n ≠ 0 :=
    coeff_natTrailingDegree_ne_zero.mpr zero
  have he := congrArg (fun f : E[X] => f.coeff n) h
  change (P.map (Int.castRingHom E)).coeff n = (expand E 2 F).coeff n at he
  rw [coeff_map,coeff_expand (by decide : 0 < 2),if_neg odd] at he
  have hz : P.coeff n = 0 := by simpa using he
  exact ne (by rw [coeff_map,hz,map_zero])

/-- Pair the unmatched factor with its reflection before reducing. -/
theorem W_reduction (P : ℤ[X]) (F : E[X]) (g : ℤ) (k : ℕ)
    (h : P.map (Int.castRingHom E) = expand E 2 F * (X - C (g : E)) ^ (k+k))
    (ne : P.map (Int.castRingHom K) ≠ 0) :
    Even (rootMultiplicity (0 : K) (P.map (Int.castRingHom K))) := by
  let H : ℤ[X] := P * (X + C g) ^ (k+k)
  have he : H.map (Int.castRingHom E) =
      expand E 2 (F * (X - (C (g : E)) ^ 2) ^ (k+k)) := by
    simp only [H,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_X,
      map_C,Int.coe_castRingHom,h,map_mul,map_pow,map_sub,expand_X,expand_C]
    rw [mul_assoc,← mul_pow,sq_sub_sq,mul_comm (X + C (g : E))]
  have even : Even (rootMultiplicity (0 : K) (H.map (Int.castRingHom K))) :=
    evenReduction H _ he
  have nn : (X + C (g : K)) ^ k ≠ 0 := by
    have hh := X_sub_C_ne_zero (-(g : K))
    rw [map_neg,sub_neg_eq_add] at hh
    exact pow_ne_zero _ hh
  simp only [H,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_X,
    map_C,Int.coe_castRingHom,pow_add] at even
  rw [rootMultiplicity_mul (mul_ne_zero ne (mul_ne_zero nn nn)),
    rootMultiplicity_mul (mul_ne_zero nn nn)] at even
  rw [Nat.even_iff] at even ⊢
  omega

/-- W from the characteristic-zero paired factorization, with integral
unmatched root and even excess. -/
theorem W_dvd (ℓ : ℕ) [CharP K ℓ] (G : Matrix I I ℤ) (t : ℤ)
    (F : E[X]) (g : ℤ) (k : ℕ)
    (factor : (G.map (Int.castRingHom E)).charpoly =
      expand E 2 F * (X - C (g : E)) ^ (k+k))
    (sq : ∃ f : K[X], (extendG (G.map (Int.castRingHom K)) (t : K)).charpoly = f ^ 2) :
    (ℓ : ℤ) ∣ t := by
  apply L6_dvd ℓ _ t _ sq
  rw [charpoly_map] at factor ⊢
  exact W_reduction G.charpoly F g k factor
    (by rw [← charpoly_map]; exact Matrix.charpoly_monic _ |>.ne_zero)

/-- If zero is an eigenvalue of the symmetric matrix G, then δ vanishes. -/
theorem W_atZero [LinearOrder E] [IsStrictOrderedRing E] {G D : Matrix I I E} {δ : E}
    (sym : Gᵀ = G) (anti : D * G + G * D = (2*δ) • (1 : Matrix I I E))
    (h : 0 ∈ G.charpoly.roots) : δ = 0 := by
  have d : G.charpoly.eval 0 = 0 := isRoot_of_mem_roots h
  rw [eval_charpoly] at d
  have dz : G.det = 0 := by simpa [det_neg] using d
  obtain ⟨v,hv,e⟩ := exists_mulVec_eq_zero_iff.mpr dz
  have f := congrArg (fun M : Matrix I I E => M *ᵥ v) anti
  dsimp only at f
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,e,mulVec_zero,zero_add,
    smul_mulVec,one_mulVec] at f
  have u : G *ᵥ (D *ᵥ v) = 0 := by
    rw [← mulVecLin_apply,← LinearMap.mem_ker,← ker_mulVecLin_transpose_mul_self,sym,
      LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec,f,mulVec_smul,e,smul_zero]
  exact (mul_eq_zero.mp ((smul_eq_zero.mp (f.symm.trans u)).resolve_right hv)).resolve_left
    two_ne_zero

/-- Spectral reduction for split, diagonalizable G in characteristic zero. -/
theorem W_spectral [LinearOrder E] [IsStrictOrderedRing E] (G : Matrix I I ℤ)
    (D : Matrix I I E) (q δ : E) (hq : q ≠ 0)
    (sym : (G.map (Int.castRingHom E))ᵀ = G.map (Int.castRingHom E))
    (even : Even (Fintype.card I))
    (sq : D * D = q • (1 : Matrix I I E))
    (anti : D * G.map (Int.castRingHom E) + G.map (Int.castRingHom E) * D =
      (2*δ) • (1 : Matrix I I E))
    (split : (G.map (Int.castRingHom E)).charpoly.Splits)
    (diag : ∀ r, Module.finrank E (Module.End.eigenspace
      (G.map (Int.castRingHom E)).mulVecLin r) =
      rootMultiplicity r (G.map (Int.castRingHom E)).charpoly) :
    Even (rootMultiplicity (0 : K) (G.map (Int.castRingHom K)).charpoly) := by
  classical
  let A := G.map (Int.castRingHom E)
  have len : Even A.charpoly.roots.card := by
    rw [split.natDegree_eq_card_roots.symm,charpoly_natDegree_eq_dim]
    exact even
  have paired : ∀ r, q*r^2 ≠ δ^2 → A.charpoly.roots.count r = A.charpoly.roots.count (-r) := by
    intro r h
    rw [count_roots,count_roots,← diag,← diag]
    exact W_pair sq anti h
  have tr : ∃ n : ℤ, A.charpoly.roots.sum = (n : E) := by
    refine ⟨G.trace,?_⟩
    rw [← trace_eq_sum_roots_charpoly_of_splits split]
    simp [trace]
  obtain ⟨F,g,k,fac⟩ := W_peel A.charpoly.roots hq len (W_atZero sym anti)
    paired tr (W_integer G)
  have factor := (split.eq_prod_roots_of_monic A.charpoly_monic).trans fac
  rw [charpoly_map] at factor ⊢
  exact W_reduction G.charpoly F g k factor
    (by rw [← charpoly_map]; exact Matrix.charpoly_monic _ |>.ne_zero)

/-- For real symmetric matrices generalized eigenvectors add no dimensions. -/
theorem W_diag (A : Matrix I I ℝ) (sym : Aᵀ = A) (r : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace A.mulVecLin r) =
      rootMultiplicity r A.charpoly := by
  let B := A - r • (1 : Matrix I I ℝ)
  have sb : Bᵀ = B := by simp [B,sym]
  let f := A.mulVecLin - r • (1 : Module.End ℝ (I → ℝ))
  have fb (x : I → ℝ) : f x = B *ᵥ x := by
    simp [f,B,sub_mulVec,smul_mulVec]
  have step (x : I → ℝ) (h : f (f x) = 0) : f x = 0 := by
    rw [fb,fb] at h
    rw [fb,← mulVecLin_apply,← LinearMap.mem_ker,← ker_mulVecLin_transpose_mul_self,
      sb,LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec]
    exact h
  have reduce (m : ℕ) (x : I → ℝ) (h : (f ^ m) x = 0) : f x = 0 := by
    induction m generalizing x with
    | zero => rw [pow_zero,Module.End.one_apply] at h; rw [h,map_zero]
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply] at h
      exact step x (ih (f x) h)
  have eq : Module.End.maxGenEigenspace A.mulVecLin r =
      Module.End.eigenspace A.mulVecLin r := by
    apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
    intro x hx
    obtain ⟨m,hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
    rw [Module.End.mem_eigenspace_iff]
    exact sub_eq_zero.mp (reduce m x hm)
  have h := LinearMap.finrank_maxGenEigenspace_eq A.mulVecLin r
  rw [eq,charpoly_mulVecLin] at h
  exact h

/-- In every residue field, the multiplicity of zero in the reduced
characteristic polynomial of G is even. -/
theorem W_parity (G : Matrix I I ℤ)
    (D : Matrix I I ℝ) (q δ : ℝ) (hq : q ≠ 0) (sym : Gᵀ = G)
    (even : Even (Fintype.card I))
    (sq : D * D = q • (1 : Matrix I I ℝ))
    (anti : D * G.map (Int.castRingHom ℝ) + G.map (Int.castRingHom ℝ) * D =
      (2*δ) • (1 : Matrix I I ℝ)) :
    Even (rootMultiplicity (0 : K) (G.map (Int.castRingHom K)).charpoly) := by
  have sy : (G.map (Int.castRingHom ℝ))ᵀ = G.map (Int.castRingHom ℝ) := by
    exact congrArg (fun M : Matrix I I ℤ => M.map (Int.castRingHom ℝ)) sym
  have herm : (G.map (Int.castRingHom ℝ)).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
    exact sy
  exact W_spectral G D q δ hq sy even sq anti herm.splits_charpoly (W_diag _ sy)

/-- W for an integer symmetric G of even order. It is enough to have D
over the reals. The square of the enlarged characteristic polynomial is
the input supplied by L6. -/
theorem W (ℓ : ℕ) [CharP K ℓ] (G : Matrix I I ℤ) (t : ℤ)
    (D : Matrix I I ℝ) (q δ : ℝ) (hq : q ≠ 0) (sym : Gᵀ = G)
    (even : Even (Fintype.card I))
    (sq : D * D = q • (1 : Matrix I I ℝ))
    (anti : D * G.map (Int.castRingHom ℝ) + G.map (Int.castRingHom ℝ) * D =
      (2*δ) • (1 : Matrix I I ℝ))
    (square : ∃ f : K[X], (extendG (G.map (Int.castRingHom K)) (t : K)).charpoly = f ^ 2) :
    (ℓ : ℤ) ∣ t := by
  exact L6_dvd ℓ _ t (W_parity G D q δ hq sym even sq anti) square

end Pares
#print axioms Pares.W_dvd
#print axioms Pares.W_pair
#print axioms Pares.W_peel
#print axioms Pares.W_integer
#print axioms Pares.W_spectral
#print axioms Pares.W
#print axioms Pares.W_parity
