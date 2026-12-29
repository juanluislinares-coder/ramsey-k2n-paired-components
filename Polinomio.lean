import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.CharP.Defs

/-! # L6. The characteristic polynomial and the obstruction at zero.

We start in a basis adapted to an invariant self-perpendicular subspace.
The second half is dual to the first for the ambient bilinear pairing.
-/
namespace Pares
open Matrix Polynomial

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The two diagonal blocks have the same characteristic polynomial. -/
theorem L6_square (T B : Matrix J J K) :
    (fromBlocks T B 0 Tᵀ).charpoly = T.charpoly ^ 2 := by
  rw [charpoly_fromBlocks_zero₂₁,charpoly_transpose,pow_two]

/-- Self-adjointness forces the lower diagonal block to be the transpose
of the upper one. The pairing on the second half can be arbitrary. -/
theorem L6_adapted (T B D F : Matrix J J K)
    (adj : (fromBlocks T B 0 D)ᵀ * fromBlocks 0 1 1 F =
           fromBlocks 0 1 1 F * fromBlocks T B 0 D) :
    (fromBlocks T B 0 D).charpoly = T.charpoly ^ 2 := by
  have eq : Tᵀ = D := by
    ext i j
    have e := congrArg (fun M : Matrix (J ⊕ J) (J ⊕ J) K =>
      M (Sum.inl i) (Sum.inr j)) adj
    simpa [fromBlocks_transpose,fromBlocks_multiply] using e
  rw [← eq,L6_square]

/-- Q with its two last diagonal entries 0 and -t. -/
def extendG (G : Matrix I I K) (t : K) : Matrix (I ⊕ Unit ⊕ Unit) (I ⊕ Unit ⊕ Unit) K :=
  fromBlocks G 0 0 (fromBlocks (0 : Matrix Unit Unit K) 0 0
    (diagonal (fun _ : Unit => -t)))

theorem charpoly_extendG (G : Matrix I I K) (t : K) :
    (extendG G t).charpoly = G.charpoly * (X * (X - C (-t))) := by
  simp [extendG,charpoly_diagonal]

/-- A square polynomial has even multiplicity at zero, but adding the
two scalar entries would change the parity if t were nonzero. -/
theorem L6_zero (G : Matrix I I K) (t : K)
    (even : Even (rootMultiplicity 0 G.charpoly))
    (sq : ∃ f : K[X], (extendG G t).charpoly = f ^ 2) : t = 0 := by
  classical
  by_contra nt
  obtain ⟨f,hf⟩ := sq
  have nz : f * f ≠ 0 := by
    rw [← pow_two,← hf]
    exact (extendG G t).charpoly_monic.ne_zero
  have step := congrArg (rootMultiplicity (0 : K)) hf
  have unit : rootMultiplicity (0 : K) X = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : K)))
  have hn : (0 : K) ≠ -t := by simpa [eq_comm] using nt
  have prod := mul_ne_zero (X_ne_zero (R := K)) (X_sub_C_ne_zero (-t))
  rw [charpoly_extendG,pow_two,rootMultiplicity_mul nz,
    rootMultiplicity_mul (mul_ne_zero G.charpoly_monic.ne_zero prod),
    rootMultiplicity_mul prod,unit,rootMultiplicity_X_sub_C,if_neg hn] at step
  obtain ⟨k,hk⟩ := even
  omega

/-- Integer divisibility, allowing any field of characteristic ℓ. -/
theorem L6_dvd (ℓ : ℕ) [CharP K ℓ] (G : Matrix I I K) (t : ℤ)
    (even : Even (rootMultiplicity 0 G.charpoly))
    (sq : ∃ f : K[X], (extendG G (t : K)).charpoly = f ^ 2) : (ℓ : ℤ) ∣ t :=
  (CharP.intCast_eq_zero_iff K ℓ t).mp (L6_zero G t even sq)

/-- Combined form. The explicit change of basis exhibits the invariant
half and its dual, while the original basis exhibits the two scalar entries. -/
theorem L6_changeBasis (ℓ : ℕ) [CharP K ℓ] (G : Matrix I I K) (t : ℤ)
    (even : Even (rootMultiplicity 0 G.charpoly))
    (e : (I ⊕ Unit ⊕ Unit) ≃ (J ⊕ J)) (P : (Matrix (J ⊕ J) (J ⊕ J) K)ˣ)
    (T B D F : Matrix J J K)
    (basis : P.val * reindex e e (extendG G (t : K)) * P⁻¹.val = fromBlocks T B 0 D)
    (adj : (fromBlocks T B 0 D)ᵀ * fromBlocks 0 1 1 F =
           fromBlocks 0 1 1 F * fromBlocks T B 0 D) : (ℓ : ℤ) ∣ t := by
  apply L6_dvd ℓ G t even
  refine ⟨T.charpoly,?_⟩
  have h := congrArg Matrix.charpoly basis
  rw [charpoly_units_conj,charpoly_reindex,L6_adapted T B D F adj] at h
  exact h

end Pares
#print axioms Pares.L6_square
#print axioms Pares.L6_adapted
#print axioms Pares.L6_dvd
#print axioms Pares.L6_changeBasis
