import ExtensionObserved
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Finite observation kernels: differentiate the actual likelihood, including
output cells of zero mass, then compute the Fisher information loss. -/
namespace Research.Observed

open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The probability of a recorded value after the parameter-independent kernel. -/
def reportLaw (p : ℝ → X → ℝ) (K : X → Y → ℝ) (θ : ℝ) (y : Y) : ℝ :=
  ∑ x, p θ x * K x y

omit [Fintype Y] in
theorem reportLaw_hasDerivAt (p : ℝ → X → ℝ) (K : X → Y → ℝ) (θ : ℝ)
    (dp : X → ℝ) (hd : ∀ x, HasDerivAt (fun t => p t x) (dp x) θ) (y : Y) :
    HasDerivAt (fun t => reportLaw p K t y) (∑ x, dp x * K x y) θ :=
  HasDerivAt.sum fun x _ => (hd x).mul_const _

omit [Fintype Y] in
/-- On the fixed positive latent support, the observed log-likelihood derivative
is the conditional mean of the latent log-likelihood derivative. -/
theorem report_score (p : ℝ → X → ℝ) (K : X → Y → ℝ) (θ : ℝ)
    (hp : ∀ x, 0 < p θ x) (hK : ∀ x y, 0 ≤ K x y)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => p t x) θ) (y : Y) :
    deriv (fun t => Real.log (reportLaw p K t y)) θ =
      observedScore (fun x y => p θ x * K x y)
        (fun x => deriv (fun t => Real.log (p t x)) θ) y := by
  have latent (x : X) : deriv (fun t => Real.log (p t x)) θ =
      deriv (fun t => p t x) θ / p θ x :=
    ((hd x).hasDerivAt.log (hp x).ne').deriv
  have weight (x : X) : p θ x * K x y * (deriv (fun t => p t x) θ / p θ x)
      = deriv (fun t => p t x) θ * K x y := by field_simp [(hp x).ne']; ring
  simp_rw [latent]
  unfold observedScore observedMass
  simp_rw [weight]
  by_cases hz : reportLaw p K θ y = 0
  · have zero : ∀ x, K x y = 0 := by
      intro x
      have hx := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hp x).le (hK x y))).mp hz x (mem_univ _)
      exact (mul_eq_zero.mp hx).resolve_left (hp x).ne'
    simp [reportLaw, zero]
  · exact ((reportLaw_hasDerivAt p K θ _ (fun x => (hd x).hasDerivAt) y).log hz).deriv

/-- Exact Fisher information lost after observing the report. -/
theorem fisher_information_loss (p : ℝ → X → ℝ) (K : X → Y → ℝ) (θ : ℝ)
    (hp : ∀ x, 0 < p θ x) (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => p t x) θ) :
    let s := fun x => deriv (fun t => Real.log (p t x)) θ
    let v := fun y => deriv (fun t => Real.log (reportLaw p K t y)) θ
    ∑ x, p θ x * (s x)^2 =
      (∑ y, reportLaw p K θ y * (v y)^2) +
        ∑ y, ∑ x, p θ x * K x y * (s x - v y)^2 := by
  dsimp only
  let s := fun x => deriv (fun t => Real.log (p t x)) θ
  have hm (x : X) : ∑ y, p θ x * K x y * (s x)^2 = p θ x * (s x)^2 := by
    rw [← sum_mul, ← mul_sum, hrow, mul_one]
  simp_rw [report_score p K θ hp hK hd]
  convert information_identity (fun x y => p θ x * K x y)
    (fun x y => mul_nonneg (hp x).le (hK x y)) s using 1
  rw [sum_comm]
  simp_rw [hm]
  rfl

end
end Research.Observed
