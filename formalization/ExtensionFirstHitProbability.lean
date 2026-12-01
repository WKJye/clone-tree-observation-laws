import ExtensionBirthDeath
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.GeomSum

/-! Exact neutral first-hit probabilities for the actual stopped birth/death words. -/
namespace Research.Evolution.FirstHit

open scoped BigOperators
noncomputable section

/-- Mass of one word under the stopped jump walk. The empty word is counted at the target. -/
def hitWeight (N i : ℕ) (p q : ℝ) (w : List Bool) : ℝ :=
  if successful N i w then p ^ w.count true * q ^ w.count false else 0

def hitProb (N : ℕ) (p q : ℝ) (i : ℕ) : ℝ := ∑' w, hitWeight N i p q w

private def firstJump : Unit ⊕ (List Bool ⊕ List Bool) ≃ List Bool where
  toFun
    | .inl _ => []
    | .inr (.inl w) => true :: w
    | .inr (.inr w) => false :: w
  invFun
    | [] => .inl ()
    | true :: w => .inr (.inl w)
    | false :: w => .inr (.inr w)
  left_inv := by rintro (⟨⟩ | ⟨w⟩ | ⟨w⟩) <;> rfl
  right_inv := by rintro (_ | ⟨b,w⟩); rfl; cases b <;> rfl

theorem hit_at_target (N : ℕ) (p q : ℝ) : hitProb N p q N = 1 := by
  classical
  have h (w : List Bool) : hitWeight N N p q w = if w = [] then 1 else 0 := by
    cases w <;> simp [hitWeight, successful]
  simp [hitProb, h]

theorem hit_at_zero {N : ℕ} (hN : 0 < N) (p q : ℝ) : hitProb N p q 0 = 0 := by
  have h (w : List Bool) : hitWeight N 0 p q w = 0 := by
    cases w <;> simp [hitWeight, successful, hN.ne]
  simp [hitProb, h]

set_option maxHeartbeats 2400000 in
theorem hit_recurrence {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    {N i : ℕ} (hi : 0 < i) (hlt : i < N) :
    hitProb N p q i = p * hitProb N p q (i+1) + q * hitProb N p q (i-1) := by
  let f := hitWeight N i p q
  have up (w : List Bool) : f (true :: w) = p * hitWeight N (i+1) p q w := by
    simp only [f, hitWeight, successful, hi, hlt, true_and, ↓reduceIte]
    split_ifs <;> simp [pow_succ]
    ring
  have down (w : List Bool) : f (false :: w) = q * hitWeight N (i-1) p q w := by
    simp only [f, hitWeight, successful, hi, hlt, true_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [pow_succ]
    ring
  have a : HasSum (fun w => f (true :: w)) (p * hitProb N p q (i+1)) := by
    simp_rw [up]
    exact ((summable_success hp hq h N (i+1)).hasSum.mul_left p)
  have b : HasSum (fun w => f (false :: w)) (q * hitProb N p q (i-1)) := by
    simp_rw [down]
    exact ((summable_success hp hq h N (i-1)).hasSum.mul_left q)
  have empty : HasSum (fun _ : Unit => f []) 0 := by
    simp [f, hitWeight, successful, hlt.ne]
  let g := fun x => f (firstJump x)
  have hab : HasSum (fun x : List Bool ⊕ List Bool => g (.inr x))
      (p * hitProb N p q (i+1) + q * hitProb N p q (i-1)) := a.sum b
  have hall : HasSum g (0 + (p * hitProb N p q (i+1) + q * hitProb N p q (i-1))) :=
    empty.sum hab
  rw [zero_add] at hall
  exact (firstJump.tsum_eq f).symm.trans hall.tsum_eq

/-- The finite geometric-sum expression covers the fair, biased and pure-birth cases. -/
theorem hit_probability {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (h : p+q=1)
    {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    hitProb N p q i =
      (∑ k ∈ Finset.range i, (q/p)^k) / (∑ k ∈ Finset.range N, (q/p)^k) := by
  let u := hitProb N p q
  have zero : u 0 = 0 := hit_at_zero hN p q
  have diff (j : ℕ) (hj : j < N) :
      u (j+1) - u j = (q/p)^j * u 1 := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      have recu : u (j+1) = p * u (j+1+1) + q * u j := by
        simpa [u] using hit_recurrence hp.le hq h (i := j+1) (by omega) hj
      have step : u (j+1+1) - u (j+1) = (q/p) * (u (j+1) - u j) := by
        field_simp
        nlinarith [congrArg (fun x : ℝ => x * u (j+1)) h]
      rw [step, ih (by omega), pow_succ]; ring
  have partialSum (j : ℕ) (hj : j ≤ N) : u j = (∑ k ∈ Finset.range j, (q/p)^k) * u 1 := by
    induction j with
    | zero => simpa using zero
    | succ j ih =>
      have hj' := ih (by omega)
      have hd := diff j (by omega)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have posSum : 0 < ∑ k ∈ Finset.range N, (q/p)^k :=
    Finset.sum_pos' (fun _ _ => pow_nonneg (div_nonneg hq hp.le) _)
      ⟨0, Finset.mem_range.mpr hN, by simp⟩
  have top := partialSum N le_rfl
  change hitProb N p q N = _ at top
  rw [hit_at_target] at top
  rw [show hitProb N p q i = u i from rfl, partialSum i hi]
  apply (eq_div_iff posSum.ne').mpr
  linear_combination -(∑ k ∈ Finset.range i, (q/p)^k) * top

theorem fair_hit_probability {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    hitProb N (1/2) (1/2) i = (i : ℝ) / N := by
  rw [hit_probability (by norm_num) (by norm_num) (by norm_num) hN hi]
  norm_num

theorem biased_hit_probability {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (h : p+q=1)
    (hne : q ≠ p) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    hitProb N p q i = (1-(q/p)^i) / (1-(q/p)^N) := by
  rw [hit_probability hp hq h hN hi]
  have hr : q/p ≠ 1 := fun hh => hne ((div_eq_one_iff_eq hp.ne').mp hh)
  rw [geom_sum_eq hr, geom_sum_eq hr, div_div_div_cancel_right₀ (sub_ne_zero.mpr hr)]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

theorem hit_from_one_eq_path_mass (m : ℕ) (p q : ℝ) :
    hitProb (m+1) p q 1 = mass p q m (fun _ => 1) := by
  simp [hitProb, hitWeight, mass]

end
end Research.Evolution.FirstHit
