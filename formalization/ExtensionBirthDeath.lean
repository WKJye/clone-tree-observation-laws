import ExtensionEvolution
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! First-hit jump paths for E06. True is a birth, false a death. Zero and
the target are absorbing; the walk stops at the first success. The function
assigned to each jump path can be the conditional payoff after integrating
out parent identities, marks and neutral exponential holding times. -/
namespace Research.Evolution.FirstHit
open scoped BigOperators
noncomputable section

def successful (N : ℕ) : ℕ → List Bool → Prop
  | i, [] => i = N
  | i, b::w => 0 < i ∧ i < N ∧ successful N (if b then i+1 else i-1) w

instance (N i : ℕ) (w : List Bool) : Decidable (successful N i w) := Classical.propDecidable _

theorem net_births {N i : ℕ} {w : List Bool} (h : successful N i w) :
    i + w.count true = N + w.count false := by
  induction w generalizing i with
  | nil => simpa [successful] using h
  | cons b w ih =>
    obtain ⟨hi, _, htail⟩ := h
    cases b <;> simp at htail ⊢ <;> have hn := ih htail <;> omega

def mass (p q : ℝ) (m : ℕ) (F : List Bool → ℝ) : ℝ :=
  ∑' w : List Bool, if successful (m+1) 1 w then
    p^(w.count true)*q^(w.count false)*F w else 0

theorem mass_swap (p q : ℝ) (hq : q ≠ 0) (m : ℕ) (F : List Bool → ℝ) :
    mass p q m F = (p/q)^m * mass q p m F := by
  unfold mass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  split_ifs with h
  · have hn := net_births h
    have hb : w.count true = w.count false + m := by omega
    rw [hb]
    exact swap_path p q hq _ _ _
  · simp

/-- The normalized successful-path laws agree on every bounded path payoff.
The identity also holds for every real-valued payoff with a defined path sum. -/
theorem conditional_swap {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) (F : List Bool → ℝ) :
    mass p q m F / mass p q m (fun _ => 1) = mass q p m F / mass q p m (fun _ => 1) := by
  rw [mass_swap p q hq m F, mass_swap p q hq m (fun _ => 1)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (div_ne_zero hp hq))

private def words (N i : ℕ) : ℕ → Finset (List Bool)
  | 0 => if i = N then {[]} else ∅
  | n+1 => if i = N then {[]} else if 0 < i ∧ i < N then
      ((words N (i+1) n).image (List.cons true)) ∪
      ((words N (i-1) n).image (List.cons false)) else ∅

private theorem mem_words {N i n : ℕ} {w : List Bool} (h : successful N i w)
    (hl : w.length ≤ n) : w ∈ words N i n := by
  induction n generalizing i w with
  | zero => cases w with
    | nil => have he : i = N := h; simp [words, he]
    | cons b w => simp at hl
  | succ n ih =>
    cases w with
    | nil => simp_all [words, successful]
    | cons b w =>
      obtain ⟨hi,hiN,hw⟩ := h
      have he := ne_of_lt hiN
      cases b <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte] at hw
      · exact (by
          rw [words, if_neg he, if_pos ⟨hi,hiN⟩]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, ih hw (by simpa using hl), rfl⟩))
      · exact (by
          rw [words, if_neg he, if_pos ⟨hi,hiN⟩]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, ih hw (by simpa using hl), rfl⟩))

private def prob (p q : ℝ) (w : List Bool) : ℝ := p^(w.count true)*q^(w.count false)

private theorem prefix_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    (N i n : ℕ) : ∑ w ∈ words N i n, prob p q w ≤ 1 := by
  induction n generalizing i with
  | zero => by_cases hi : i = N <;> simp [words, hi, prob]
  | succ n ih =>
    by_cases he : i = N
    · simp [words, he, prob]
    by_cases hinside : 0 < i ∧ i < N
    · have hd : Disjoint ((words N (i+1) n).image (List.cons true))
          ((words N (i-1) n).image (List.cons false)) := by
        simp [Finset.disjoint_left]
      rw [words, if_neg he, if_pos hinside, Finset.sum_union hd,
        Finset.sum_image (by intro a _ b _ h'; simpa using h'),
        Finset.sum_image (by intro a _ b _ h'; simpa using h')]
      have ht (w : List Bool) : prob p q (true::w) = p*prob p q w := by simp [prob, pow_succ]; ring
      have hf (w : List Bool) : prob p q (false::w) = q*prob p q w := by simp [prob, pow_succ]; ring
      simp_rw [ht, hf, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left (ih (i+1)) hp, mul_le_mul_of_nonneg_left (ih (i-1)) hq]
    · simp [words, he, hinside]

private def successWeight (N i : ℕ) (p q : ℝ) (w : List Bool) :=
  if successful N i w then prob p q w else 0

private theorem weight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (N i : ℕ) (w : List Bool) :
    0 ≤ successWeight N i p q w := by unfold successWeight prob; split <;> positivity

/-- First-hit words are a prefix-free family; their total jump probability is finite. -/
theorem summable_success {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    (N i : ℕ) : Summable (fun w : List Bool => if successful N i w then
      p^(w.count true)*q^(w.count false) else 0) := by
  change Summable (successWeight N i p q)
  apply summable_of_sum_le (fun w => weight_nonneg hp hq N i w) (c := 1)
  intro s
  let n := s.sup List.length
  let good := s.filter (successful N i)
  have hsub : good ⊆ words N i n := by
    intro w hw
    obtain ⟨hin,hs⟩ := Finset.mem_filter.mp hw
    exact mem_words hs (Finset.le_sup (f := List.length) hin)
  calc
    ∑ w ∈ s, successWeight N i p q w = ∑ w ∈ good, prob p q w := by
      simp [good, successWeight, Finset.sum_filter]
    _ ≤ ∑ w ∈ words N i n, prob p q w := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w _ _ => by unfold prob; positivity)
    _ ≤ 1 := prefix_bound hp hq h N i n

/-- Bounded event payoffs such as conditional terminal-tree probabilities define an
absolutely convergent series on the countable successful-path space. -/
theorem summable_payoff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1)
    (N i : ℕ) (F : List Bool → ℝ) (hf : ∀ w, 0 ≤ F w ∧ F w ≤ 1) :
    Summable (fun w => if successful N i w then
      p^(w.count true)*q^(w.count false)*F w else 0) := by
  apply (summable_success hp hq h N i).of_nonneg_of_le
  · intro w
    split_ifs
    · exact mul_nonneg (by positivity) (hf w).1
    · exact le_rfl
  · intro w
    split_ifs
    · exact mul_le_of_le_one_right (by positivity) (hf w).2
    · exact le_rfl

private theorem straight_path (i m : ℕ) (hi : 0 < i) :
    successful (i+m) i (List.replicate m true) := by
  induction m generalizing i with
  | zero => simp [successful]
  | succ m ih =>
    simp only [List.replicate_succ, successful, ↓reduceIte]
    exact ⟨hi, by omega, by convert ih (i+1) (by omega) using 1; omega⟩

/-- The all-birth path has positive mass, so conditional probabilities use a
strictly positive denominator even if the unconditioned walk is subcritical. -/
theorem success_mass_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (h : p+q=1) (m : ℕ) :
    0 < mass p q m (fun _ => 1) := by
  have hs := summable_success hp.le hq h (m+1) 1
  let f := successWeight (m+1) 1 p q
  have hstraight : successful (m+1) 1 (List.replicate m true) := by
    simpa [Nat.add_comm] using straight_path 1 m (by decide)
  have hv : 0 < f (List.replicate m true) := by
    simpa [f, successWeight, hstraight, prob, List.count_replicate] using pow_pos hp m
  have hle := hs.le_tsum (List.replicate m true) (fun j _ => weight_nonneg hp.le hq (m+1) 1 j)
  simpa [mass, f, successWeight, prob] using hv.trans_le hle

end
end Research.Evolution.FirstHit
