import ExtensionObserved
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum

/-! Similar tests for the three-cell fork experiment (E06-8 §5).
Binomial completeness forces an exact level in each mutation-count stratum. -/
namespace Research.Observed.ForkTest
open Finset Polynomial
noncomputable section

def binMass (n k : ℕ) (u : ℝ) := (n.choose k : ℝ)*u^k*(1-u)^(n-k)

theorem bin_total (n : ℕ) (u : ℝ) : ∑ k ∈ range (n+1), binMass n k u = 1 := by
  have h := add_pow u (1-u) n
  rw [show u+(1-u) = 1 by ring, one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro k _
  unfold binMass
  ring

/-- Every interior mutation probability is allowed; no smoothness or prior on
the unknown probability is needed. -/
theorem bin_complete (n : ℕ) (v : ℕ → ℝ)
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∑ k ∈ range (n+1), binMass n k u*v k = 0)
    {j : ℕ} (hj : j ≤ n) : v j = 0 := by
  let P : ℝ[X] := ∑ k ∈ range (n+1), monomial k ((n.choose k : ℝ)*v k)
  have root (x : ℝ) (hx : 0 < x) : P.IsRoot x := by
    have h1 : 0 < 1+x := by linarith
    have h0 := h (x/(1+x)) (div_pos hx h1) ((div_lt_one h1).mpr (by linarith))
    have hx' : 1-x/(1+x) = 1/(1+x) := by field_simp
    have term (k : ℕ) (hk : k ∈ range (n+1)) :
        binMass n k (x/(1+x))*v k * (1+x)^n = (n.choose k : ℝ)*v k*x^k := by
      have e : k+(n-k)=n := Nat.add_sub_of_le (by simpa [Nat.lt_succ_iff] using mem_range.mp hk)
      unfold binMass
      rw [hx', div_pow, div_pow, one_pow]
      rw [show (1+x)^n = (1+x)^k*(1+x)^(n-k) by rw [← pow_add, e]]
      field_simp
      ring
    unfold IsRoot
    simp only [P, eval_finset_sum, eval_monomial]
    calc
      _ = ∑ k ∈ range (n+1), binMass n k (x/(1+x))*v k*(1+x)^n :=
        sum_congr rfl fun k hk => (term k hk).symm
      _ = 0 := by rw [← sum_mul, h0, zero_mul]
  have Pzero := P.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0:ℝ)).mono root)
  have coeff := congrArg (fun Q : ℝ[X] => Q.coeff j) Pzero
  have hmem : j ∈ range (n+1) := mem_range.mpr (by omega)
  simpa [P, finset_sum_coeff, coeff_monomial, hmem, Nat.choose_pos hj |>.ne', eq_comm] using coeff

theorem similar_iff (n : ℕ) (level : ℕ → ℝ) (α : ℝ) :
    (∀ u : ℝ, 0 < u → u < 1 → ∑ k ∈ range (n+1), binMass n k u*level k = α) ↔
      ∀ k ≤ n, level k = α := by
  constructor
  · intro h k hk
    apply sub_eq_zero.mp
    apply bin_complete n (fun j => level j-α) _ hk
    intro u hu hu'
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, bin_total, one_mul, h u hu hu', sub_self]
  · intro h u _ _
    calc
      _ = ∑ k ∈ range (n+1), binMass n k u*α :=
        sum_congr rfl fun k hk => by rw [h k (Nat.le_of_lt_succ (mem_range.mp hk))]
      _ = α := by rw [← sum_mul, bin_total, one_mul]

/-- Independently applying the finite Neyman–Pearson rule in each stratum
maximizes power for every interior nuisance value among all similar tests. -/
theorem best_similar {X : Type*} [Fintype X] (n : ℕ)
    (null alt test competitor : ℕ → X → ℝ) (cut : ℕ → ℝ) (α : ℝ)
    (hc : ∀ k, 0 ≤ cut k) (hcomp : ∀ k x, 0 ≤ competitor k x ∧ competitor k x ≤ 1)
    (above : ∀ k x, cut k*null k x < alt k x → test k x = 1)
    (below : ∀ k x, alt k x < cut k*null k x → test k x = 0)
    (hφ : ∀ k ≤ n, ∑ x, null k x * test k x = α)
    (hψ : ∀ u : ℝ, 0 < u → u < 1 →
      ∑ k ∈ range (n+1), binMass n k u*(∑ x, null k x*competitor k x) = α)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (∑ k ∈ range (n+1), binMass n k u*(∑ x, alt k x*competitor k x)) ≤
      ∑ k ∈ range (n+1), binMass n k u*(∑ x, alt k x*test k x) := by
  have he := (similar_iff n _ α).mp hψ
  apply sum_le_sum
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hw : 0 ≤ binMass n k u := by unfold binMass; have := sub_pos.mpr hu'; positivity
  apply mul_le_mul_of_nonneg_left _ hw
  apply optimal_test univ _ _ _ _ (hc k) (fun x _ => (hcomp k x).1) (fun x _ => (hcomp k x).2)
    (fun x _ => above k x) (fun x _ => below k x)
  rw [he k hkn, hφ k hkn]

end
end Research.Observed.ForkTest
