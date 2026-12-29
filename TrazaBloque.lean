import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace identities on one support component
The adjugate proof works over the integers, without passing to an eigenbasis. -/

namespace Pares
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
variable {A U : Matrix I I ℤ} {p α : ℤ}

theorem blockTrace (sq : A * A = p • (1 : Matrix I I ℤ))
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ)) :
    p * U.trace = α * A.trace := by
  have e := congrArg (fun B => (A * B).trace) h
  change (A * (A * U + U * A)).trace = (A * ((2 * α) • (1 : Matrix I I ℤ))).trace at e
  rw [Matrix.mul_add, trace_add, trace_mul_cycle' A U A, ← Matrix.mul_assoc,
    sq, Matrix.smul_mul, Matrix.one_mul, trace_smul, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc] at e
  omega

/-- A nonzero trace forces every anticommuting matrix to be singular. -/
theorem antiSingular (ha : A.trace ≠ 0) (h : A * U = -(U * A)) :
    U.det = 0 := by
  have e := congrArg (fun B => (B * U.adjugate).trace) h
  change (A * U * U.adjugate).trace = (-(U * A) * U.adjugate).trace at e
  rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.neg_mul, trace_neg, trace_mul_cycle, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp (show U.det * A.trace = 0 by omega)).resolve_right ha

/-- The commutator divided by two is integral, and anticommutes with A. -/
theorem blockAnti
    (h : A * U + U * A = (2 * α) • (1 : Matrix I I ℤ)) :
    A * (A * U - α • (1 : Matrix I I ℤ)) = -((A * U - α • (1 : Matrix I I ℤ)) * A) := by
  have eq : U * A = (2 * α) • (1 : Matrix I I ℤ) - A * U := eq_sub_of_add_eq' h
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc A U A, eq, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, two_mul, add_smul]
  abel

end Pares
#print axioms Pares.blockTrace
#print axioms Pares.antiSingular
#print axioms Pares.blockAnti
