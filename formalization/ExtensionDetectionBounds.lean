import ExtensionObserved
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! E06-8 finite experiments. The functions a and b are square roots of the two
mass functions. This includes atoms that occur under only one hypothesis. -/
namespace Research.Observed.Detection
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

def affinity (a b : X → ℝ) := ∑ x, a x * b x

def iidRoot (a : X → ℝ) (r : ℕ) (x : Fin r → X) := ∏ i, a (x i)

theorem iid_affinity (a b : X → ℝ) (r : ℕ) :
    affinity (iidRoot a r) (iidRoot b r) = affinity a b ^ r := by
  classical
  unfold affinity iidRoot
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (x : X) => a x * b x)]
  simp

theorem iid_normalized {a : X → ℝ} (ha : ∑ x, a x ^ 2 = 1) (r : ℕ) :
    ∑ x, iidRoot a r x ^ 2 = 1 := by
  simpa [affinity, ← sq, ha] using iid_affinity a a r

/-- A two-sided bound on the total variation in a finite experiment. -/
theorem variation_bound (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (pa : ∑ x, a x ^ 2 = 1) (pb : ∑ x, b x ^ 2 = 1) :
    (∑ x, |b x ^ 2 - a x ^ 2|)^2 ≤ 4 * (1 - affinity a b ^ 2) := by
  have factor (x : X) : |b x ^ 2 - a x ^ 2| = |b x-a x| *(b x+a x) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hb x) (ha x))]
    exact mul_comm _ _
  have minus : ∑ x, |b x-a x|^2 = 2-2*affinity a b := by
    simp_rw [sq_abs, sub_sq, sum_add_distrib, sum_sub_distrib]
    unfold affinity
    simp_rw [show ∀ x, 2*b x*a x = 2*(a x*b x) by intro x; ring, ← mul_sum, pa, pb]
    ring
  have plus : ∑ x, (b x+a x)^2 = 2+2*affinity a b := by
    simp_rw [add_sq, sum_add_distrib]
    unfold affinity
    simp_rw [show ∀ x, 2*b x*a x = 2*(a x*b x) by intro x; ring, ← mul_sum, pa, pb]
    ring
  simp_rw [factor]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => |b x-a x|) (fun x => b x+a x)
  rw [minus, plus] at h
  linarith only [h]

/-- Difference in rejection probabilities of any randomized test. -/
theorem testing_variation (a b φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (pa : ∑ x, a x ^ 2 = 1) (pb : ∑ x, b x ^ 2 = 1) :
    2*((∑ x, b x ^ 2 * φ x) - ∑ x, a x ^ 2 * φ x) ≤ ∑ x, |b x ^ 2 - a x ^ 2| := by
  have point (x : X) : 2*(b x ^ 2*φ x-a x ^ 2*φ x) ≤
      |b x ^ 2-a x ^ 2| + (b x ^ 2-a x ^ 2) := by
    by_cases h : 0 ≤ b x^2-a x^2
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sub_nonneg.mpr (hφ x).2)]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hφ x).1]
  have h := sum_le_sum (fun x (_ : x ∈ univ) => point x)
  simpa only [← mul_sum, sum_sub_distrib, sum_add_distrib, pa, pb, sub_self, add_zero] using h

/-- Necessary affinity condition for any pair of type-I and type-II bounds. -/
theorem necessary {a b φ : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (pa : ∑ x, a x^2 = 1) (pb : ∑ x, b x^2 = 1)
    {α β : ℝ} (hgap : α+β ≤ 1) (hα : ∑ x, a x^2 * φ x ≤ α)
    (hβ : 1-(∑ x, b x^2 * φ x) ≤ β) :
    (1-α-β)^2 ≤ 1-affinity a b ^ 2 := by
  have t := testing_variation a b φ hφ pa pb
  have v := variation_bound a b ha hb pa pb
  have hle : 2*(1-α-β) ≤ ∑ x, |b x ^ 2-a x ^ 2| := by linarith
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1-α-β)) hle 2]

/-- The likelihood-ratio threshold with square-root cutoff c attains both bounds. -/
theorem threshold_errors (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    {c : ℝ} (hc : 0 < c) :
    (∑ x, if c*a x < b x then a x^2 else 0) ≤ affinity a b / c ∧
    (∑ x, if c*a x < b x then 0 else b x^2) ≤ c * affinity a b := by
  constructor
  · apply (le_div_iff₀ hc).mpr
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left h.le (ha x)]
    · simpa using mul_nonneg (ha x) (hb x)
  · unfold affinity
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · exact mul_nonneg hc.le (mul_nonneg (ha x) (hb x))
    · nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (hb x)]

theorem iid_necessary {a b : X → ℝ} {r : ℕ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (pa : ∑ x, a x^2 = 1) (pb : ∑ x, b x^2 = 1)
    {φ : (Fin r → X) → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {α β : ℝ} (hgap : α+β ≤ 1) (hα : ∑ x, iidRoot a r x ^ 2 * φ x ≤ α)
    (hβ : 1-(∑ x, iidRoot b r x ^ 2 * φ x) ≤ β) :
    (1-α-β)^2 ≤ 1-(affinity a b ^ r)^2 := by
  rw [← iid_affinity]
  exact necessary (fun x => prod_nonneg fun i _ => ha (x i))
    (fun x => prod_nonneg fun i _ => hb (x i)) hφ (iid_normalized pa r)
    (iid_normalized pb r) hgap hα hβ

theorem iid_sufficient (a b : X → ℝ) {r : ℕ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : affinity a b ^ r ≤ Real.sqrt (α*β)) :
    ∃ reject : (Fin r → X) → Prop, ∃ _ : DecidablePred reject,
      (∑ x, if reject x then iidRoot a r x^2 else 0) ≤ α ∧
      (∑ x, if reject x then 0 else iidRoot b r x^2) ≤ β := by
  let c := Real.sqrt (α*β) / α
  have hs := Real.sq_sqrt (mul_nonneg hα.le hβ.le)
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 (mul_pos hα hβ)) hα
  have ht := threshold_errors (iidRoot a r) (iidRoot b r)
    (fun x => prod_nonneg fun i _ => ha (x i)) (fun x => prod_nonneg fun i _ => hb (x i)) hc
  rw [iid_affinity] at ht
  refine ⟨_, _, ht.1.trans ((div_le_iff₀ hc).2 ?_), ht.2.trans ?_⟩
  · rwa [show α*c = Real.sqrt (α*β) by dsimp [c]; field_simp]
  · calc
      c * affinity a b ^ r ≤ c * Real.sqrt (α*β) := mul_le_mul_of_nonneg_left h hc.le
      _ = β := by
        dsimp [c]
        rw [div_mul_eq_mul_div, ← sq, hs, mul_comm, mul_div_cancel_right₀ _ hα.ne']

end
end Research.Observed.Detection
