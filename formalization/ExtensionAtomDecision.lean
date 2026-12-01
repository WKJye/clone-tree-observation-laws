import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! E06-7 finite decision for two matrix coefficient sequences. A common
annihilator is the product of the two characteristic polynomials. -/
namespace Research.ThreeCell
open Matrix Polynomial Finset
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A founder row and terminal weight vector read a scalar from the transition
matrix; the weight vector may already include the success normalizer. -/
def readRow (i : I) (w : I → ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ j, M i j * w j
  map_add' M N := by simp [add_mul, sum_add_distrib]
  map_smul' c M := by simp [mul_assoc, mul_sum]

theorem finite_matrix_test [Nonempty I] (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (f : Matrix I I ℝ →ₗ[ℝ] ℝ) (g : Matrix J J ℝ →ₗ[ℝ] ℝ) :
    (∀ n : ℕ, f (A^n) = g (B^n)) ↔
      ∀ n < Fintype.card I + Fintype.card J, f (A^n) = g (B^n) := by
  refine ⟨fun he n _ => he n, ?_⟩
  intro ht n
  let P := A.charpoly * B.charpoly
  have hm : P.Monic := A.charpoly_monic.mul B.charpoly_monic
  have hd : P.natDegree = Fintype.card I + Fintype.card J := by
    simp [P, natDegree_mul A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero]
  have h1 : P ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    have := Fintype.card_pos (α := I)
    omega
  let R := X^n %ₘ P
  have hR : R.natDegree < Fintype.card I + Fintype.card J :=
    (natDegree_modByMonic_lt _ hm h1).trans_eq hd
  have ha : aeval A P = 0 := by simp [P, aeval_self_charpoly]
  have hb : aeval B P = 0 := by simp [P, aeval_self_charpoly]
  have ea : aeval A R = A^n := by
    rw [show aeval A R = aeval A (X^n) from aeval_modByMonic_eq_self_of_root hm ha]
    simp
  have eb : aeval B R = B^n := by
    rw [show aeval B R = aeval B (X^n) from aeval_modByMonic_eq_self_of_root hm hb]
    simp
  rw [← ea, ← eb, aeval_eq_sum_range' hR, aeval_eq_sum_range' hR, map_sum, map_sum]
  exact sum_congr rfl (fun j hj => by simp [ht j (mem_range.mp hj)])

theorem finite_founder_atom_test (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (i : I) (j : J) (w : I → ℝ) (v : J → ℝ) :
    (∀ n : ℕ, (∑ k, (A^n) i k * w k) = ∑ k, (B^n) j k * v k) ↔
      ∀ n < Fintype.card I + Fintype.card J,
        (∑ k, (A^n) i k * w k) = ∑ k, (B^n) j k * v k := by
  letI : Nonempty I := ⟨i⟩
  exact finite_matrix_test A B (readRow i w) (readRow j v)

end
end Research.ThreeCell
