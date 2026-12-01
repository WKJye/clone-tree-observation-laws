import ExtensionForkTest
import ExtensionFisherScore

/-! The three-cell fork experiment, conditional on the first two events being
births. Collapse the one-mutation outcomes, which carry no selection score. -/
namespace Research.Observed.ForkTest
open Finset
noncomputable section

/-- Outcomes in order: zero mutations, one mutation, two mutations with a fork,
two mutations with a chain. a is the offspring/founder birth-rate ratio. -/
def treeMass (a u : ℝ) : Fin 4 → ℝ :=
  ![(1-u)^2, 2*u*(1-u), u^2/(1+a), u^2*a/(1+a)]

theorem tree_mass_total {a : ℝ} (ha : 0 < a) (u : ℝ) : ∑ i, treeMass a u i = 1 := by
  have hn : 1+a ≠ 0 := by linarith
  simp [Fin.sum_univ_succ, treeMass]
  field_simp
  ring

def forkObs (a u : ℝ) (b : Bool) := if b then treeMass a u 2 else 1-treeMass a u 2

theorem fork_confounding {a u : ℝ} (ha : 1 < a) (hu : 0 < u) (hu' : u < 1) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ ∀ b, forkObs a u b = forkObs 1 v b := by
  have den : 0 < 1+a := by linarith
  have x : 0 < 2/(1+a) := div_pos (by norm_num) den
  have y : 2/(1+a) < 1 := (div_lt_one den).mpr (by linarith)
  refine ⟨u*Real.sqrt (2/(1+a)), mul_pos hu (Real.sqrt_pos.mpr x), ?_, ?_⟩
  · have hs : Real.sqrt (2/(1+a)) < 1 := by nlinarith [Real.sq_sqrt x.le, Real.sqrt_nonneg (2/(1+a))]
    exact (mul_lt_mul_of_pos_left hs hu).trans_eq (mul_one u) |>.trans hu'
  · have he : treeMass a u 2 = treeMass 1 (u*Real.sqrt (2/(1+a))) 2 := by
      change u^2/(1+a) = (u*Real.sqrt (2/(1+a)))^2/(1+1)
      rw [mul_pow, Real.sq_sqrt x.le]
      ring
    intro b
    simp [forkObs, he]

/-- At every batch size the entire binary score experiment, hence any
randomized test applied to it, has exactly the displayed neutral law. -/
theorem fork_power_bounded {a u α : ℝ} (ha : 1<a) (hu : 0<u) (hu' : u<1) (r : ℕ)
    (φ : (Fin r → Bool) → ℝ)
    (level : ∀ v : ℝ, 0<v → v<1 →
      (∑ x : Fin r → Bool, (∏ i, forkObs 1 v (x i))*φ x) ≤ α) :
    (∑ x : Fin r → Bool, (∏ i, forkObs a u (x i))*φ x) ≤ α := by
  obtain ⟨v,hv,hv',he⟩ := fork_confounding ha hu hu'
  simpa only [he] using level v hv hv'

def selectionScore : Fin 4 → ℝ := ![0, 0, -(1/2), 1/2]
def mutationScore (u : ℝ) : Fin 4 → ℝ := ![-2/(1-u), (1-2*u)/(u*(1-u)), 2/u, 2/u]

theorem selection_log_derivative {u : ℝ} (hu : 0 < u) (hu' : u < 1) (i : Fin 4) :
    HasDerivAt (fun a => Real.log (treeMass a u i)) (selectionScore i) 1 := by
  have h := sub_pos.mpr hu'
  fin_cases i <;> simp [treeMass, selectionScore] <;> try exact hasDerivAt_const _ _
  · convert (((hasDerivAt_const 1 (u^2)).div ((hasDerivAt_id (1:ℝ)).const_add 1)
      (by norm_num)).log (by dsimp; positivity)) using 1
    all_goals norm_num
    all_goals field_simp
    all_goals ring
  · convert ((((hasDerivAt_id (1:ℝ)).const_mul (u^2)).div ((hasDerivAt_id (1:ℝ)).const_add 1)
      (by norm_num)).log (by dsimp; positivity)) using 1
    all_goals norm_num
    all_goals field_simp
    all_goals ring

theorem mutation_log_derivative {u : ℝ} (hu : 0 < u) (hu' : u < 1) (i : Fin 4) :
    HasDerivAt (fun v => Real.log (treeMass 1 v i)) (mutationScore u i) u := by
  have hs := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)
  have h := sub_pos.mpr hu'
  have pow2 := (hasDerivAt_id u).pow 2
  have h2 := pow2.div_const (2:ℝ)
  fin_cases i <;> simp [treeMass, mutationScore]
  · convert ((hs.pow 2).log (by dsimp; positivity)) using 1
    all_goals dsimp
    all_goals field_simp
    all_goals ring
  · convert ((((hasDerivAt_id u).const_mul 2).mul hs).log (by dsimp; positivity)) using 1
    all_goals dsimp
    all_goals field_simp
    all_goals ring
  · convert (h2.log (by dsimp; positivity)) using 1
    all_goals norm_num
    all_goals field_simp
    all_goals ring
  · convert (h2.log (by dsimp; positivity)) using 1
    all_goals norm_num
    all_goals field_simp
    all_goals ring

theorem fork_information (u : ℝ) :
    (∑ i, treeMass 1 u i * selectionScore i^2) = u^2/4 ∧
    (∑ i, treeMass 1 u i * selectionScore i * mutationScore u i) = 0 := by
  simp [treeMass, selectionScore, mutationScore, Fin.sum_univ_succ]
  norm_num
  ring

end
end Research.Observed.ForkTest
