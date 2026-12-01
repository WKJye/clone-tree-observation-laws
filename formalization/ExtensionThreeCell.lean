import ExtensionFirstHitProbability
import ExtensionPairScore
import Mathlib.Analysis.SpecificLimits.Basic

/-! Three-cell neutral first hitting (E06-7 and E06-9). A return from population
one to one has two outcomes: the surviving cell keeps its clonal depth, or
inherits a new mutant depth. Sum over arbitrarily many returns before success. -/
namespace Research.ThreeCell
open Research.Evolution.FirstHit
noncomputable section

/-- Probability weight of k successive two-jump returns with exactly d depth increases. -/
def loops (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k+1, 0 => a * loops a b k 0
  | k+1, d+1 => a * loops a b k (d+1) + b * loops a b k d

private theorem loops_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k d : ℕ) :
    0 ≤ loops a b k d ∧ loops a b k d ≤ (a+b)^k := by
  induction k generalizing d with
  | zero => simp only [loops, pow_zero]; split <;> constructor <;> norm_num
  | succ k ih =>
    cases d with
    | zero =>
      rw [loops, pow_succ]
      constructor
      · exact mul_nonneg ha (ih 0).1
      · nlinarith [mul_le_mul_of_nonneg_left (ih 0).2 ha,
          mul_nonneg hb (pow_nonneg (add_nonneg ha hb) k)]
    | succ d =>
      rw [loops, pow_succ]
      exact ⟨add_nonneg (mul_nonneg ha (ih _).1) (mul_nonneg hb (ih d).1), by
        nlinarith [mul_le_mul_of_nonneg_left (ih (d+1)).2 ha, mul_le_mul_of_nonneg_left (ih d).2 hb]⟩

/-- Sum all possible return counts before the last pair of births. -/
def occupation (a b : ℝ) (d : ℕ) := ∑' k, loops a b k d

theorem occupation_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < 1) (d : ℕ) :
    occupation a b d = (b/(1-a))^d / (1-a) := by
  have hs (j : ℕ) : Summable (fun k => loops a b k j) :=
    (summable_geometric_of_lt_one (add_nonneg ha hb) h).of_nonneg_of_le
      (fun k => (loops_bound ha hb k j).1) (fun k => (loops_bound ha hb k j).2)
  have ne : 1-a ≠ 0 := by linarith
  induction d with
  | zero =>
    have recu := (hs 0).tsum_eq_zero_add
    change occupation a b 0 = 1 + ∑' k, a * loops a b k 0 at recu
    rw [tsum_mul_left] at recu
    change occupation a b 0 = 1 + a * occupation a b 0 at recu
    rw [pow_zero, eq_div_iff ne]
    linarith
  | succ j ih =>
    have recu := (hs (j+1)).tsum_eq_zero_add
    change occupation a b (j+1) = 0 + ∑' k, (a * loops a b k (j+1) + b * loops a b k j) at recu
    rw [zero_add, ((hs (j+1)).mul_left a).tsum_add ((hs j).mul_left b),
      tsum_mul_left, tsum_mul_left] at recu
    change occupation a b (j+1) = a*occupation a b (j+1) + b*occupation a b j at recu
    rw [ih] at recu
    rw [pow_succ, eq_div_iff ne]
    linear_combination recu

/-- In a neutral return the first event must be a birth and the second a death.
Depth increases precisely when the newborn was a mutant and the old cell died. -/
def upMass (p u : ℝ) := p * u * ((1-p)/2)
def stayMass (p u : ℝ) := p*(1-u)*(1-p) + p*u*((1-p)/2)
def forkMass (p u : ℝ) := p*u*(p*u/2)

theorem return_total (p u : ℝ) : stayMass p u + upMass p u = p*(1-p) := by
  unfold upMass stayMass; ring

theorem neutral_success {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    hitProb 3 p (1-p) 1 = p^2 / (1-p*(1-p)) := by
  rw [hit_probability hp (sub_nonneg.mpr hp') (by ring) (by decide) (by decide)]
  have den : (∑ j ∈ Finset.range 3, ((1-p)/p)^j) = (1-p*(1-p))/p^2 := by
    simp [Finset.sum_range_succ]
    field_simp
    ring
  rw [den]
  simp [Finset.sum_range_succ, one_div]

def fullAtom (p u : ℝ) (d : ℕ) :=
  occupation (stayMass p u) (upMass p u) d * forkMass p u / hitProb 3 p (1-p) 1

def depthRatio (p u : ℝ) := upMass p u / (1-stayMass p u)

private theorem rates {p u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ stayMass p u ∧ 0 ≤ upMass p u ∧ stayMass p u + upMass p u < 1 := by
  have q := sub_nonneg.mpr hp'
  have v := sub_nonneg.mpr hu'
  refine ⟨by unfold stayMass; positivity, by unfold upMass; positivity, ?_⟩
  rw [return_total]
  nlinarith [sq_nonneg (p-1/2)]

theorem depth_ratio_range {p u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ depthRatio p u ∧ depthRatio p u < 1 := by
  obtain ⟨_, h1, h2⟩ := rates hp hp' hu hu'
  have hd : 0 < 1-stayMass p u := by linarith
  exact ⟨div_nonneg h1 hd.le, (div_lt_one hd).mpr (by linarith)⟩

/-- The total positive mass is u²/2. Conditional on a positive score the depths
are geometric. The positive scores of the full tree are 2/(2+3d). -/
theorem full_atom_eq {p u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (d : ℕ) :
    fullAtom p u d = (u^2/2) * (1-depthRatio p u) * depthRatio p u ^ d := by
  obtain ⟨ha,hb,ht⟩ := rates hp hp' hu hu'
  have hsum := return_total p u
  have hden : 1-stayMass p u ≠ 0 := by linarith
  have hv : 1-p*(1-p) ≠ 0 := by linarith
  unfold fullAtom depthRatio
  rw [occupation_eq ha hb ht, neutral_success hp hp']
  generalize (upMass p u / (1-stayMass p u))^d = z
  unfold forkMass
  rw [← hsum]
  field_simp [hden, hp.ne', show 1-(stayMass p u+upMass p u) ≠ 0 by linarith]
  ring

theorem total_positive {p u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑' d, fullAtom p u d = u^2/2 := by
  obtain ⟨h0,h1⟩ := depth_ratio_range hp hp' hu hu'
  simp_rw [full_atom_eq hp hp' hu hu']
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  field_simp [ne_of_gt (sub_pos.mpr h1)]
  ring

/-- In the specified two-cell sample a fork is reported positively only for the
one sister pair among the three possible pairs, with both members detected. -/
theorem sampled_atom_eq {p u : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (e : ℝ) (d : ℕ) : fullAtom p u d * (e^2/3) =
      (u^2*e^2/6) * (1-depthRatio p u) * depthRatio p u ^ d := by
  rw [full_atom_eq hp hp' hu hu']; ring

open ExtensionExtrema ExtensionExtrema.CloneTree Research.Observed.Pair

/-- The living parent of the final fork contributes one cell, unless the
parent is excluded by sampling just the two sisters. -/
def forkTree (self : ℝ) : ℕ → CloneTree
  | 0 => .node self 2 (fun _ => tip 1)
  | d+1 => up 0 (forkTree self d)

theorem fork_tree_values (s : ℝ) (d : ℕ) :
    (forkTree s d).mass = s+2 ∧ (forkTree s d).num = 2 ∧
      (forkTree s d).den = 2 + d*(s+2) := by
  induction d with
  | zero =>
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    simp [forkTree, CloneTree.mass, num, den, tip_vals, tip, h, hlog]
  | succ d ih =>
    obtain ⟨hm,hd,hn⟩ := up_vals 0 (forkTree s d)
    simp only [forkTree, hm, hd, hn, ih.1, ih.2.1, ih.2.2, zero_add, Nat.cast_succ]
    exact ⟨trivial,trivial,by ring⟩

theorem full_fork_tree_score (d : ℕ) : (forkTree 1 d).score = 2/(2+3*d) := by
  obtain ⟨_,hn,hd⟩ := fork_tree_values 1 d
  rw [score, hn, hd]
  ring

theorem sampled_fork_tree_score (d : ℕ) : (forkTree 0 d).score = 1/(1+d) := by
  obtain ⟨_,hn,hd⟩ := fork_tree_values 0 d
  rw [score, hn, hd]
  have hpos : 0 < 1+(d : ℝ) := by positivity
  field_simp
  ring

/-- The conditional score law identifies the mutation probability and the
unordered pair of birth/death jump probabilities. -/
theorem neutral_identifiability {p q u w : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) (hw : 0 < w) (hw' : w ≤ 1) :
    (∀ d, fullAtom p u d = fullAtom q w d) ↔ u=w ∧ (p=q ∨ p=1-q) := by
  have formula (r t : ℝ) : depthRatio r t =
      (r*(1-r)*t)/(2-2*(r*(1-r))+r*(1-r)*t) := by
    unfold depthRatio
    rw [← div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)
      (r*(1-r)*t) (2-2*(r*(1-r))+r*(1-r)*t)]
    unfold upMass stayMass
    congr 1 <;> ring
  constructor
  · intro he
    have ht := (tsum_congr he)
    rw [total_positive hp hp' hu.le hu', total_positive hq hq' hw.le hw'] at ht
    have eu : u=w := by nlinarith [sq_nonneg (u-w), mul_self_inj_of_nonneg hu.le hw.le]
    subst w
    have ha := he 0
    rw [full_atom_eq hp hp' hu.le hu', full_atom_eq hq hq' hu.le hw'] at ha
    simp only [pow_zero, mul_one] at ha
    have er : depthRatio p u = depthRatio q u := by
      have h1 := mul_left_cancel₀ (show u^2/2 ≠ 0 by positivity) ha
      linarith
    rw [formula, formula] at er
    have pos (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
        0 < 2-2*(r*(1-r))+r*(1-r)*u := by
      nlinarith [sq_nonneg (r-1/2), mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hr')) hu.le]
    have eh := (div_eq_div_iff (pos p hp hp').ne' (pos q hq hq').ne').mp er
    have ez : u*((p-q)*(p-(1-q))) = 0 := by linear_combination -eh / 2
    have ef := mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left hu.ne')
    exact ⟨rfl, ef.imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨rfl,hpEq⟩ d
    rw [full_atom_eq hp hp' hu.le hu', full_atom_eq hq hq' hu.le hw', formula, formula]
    rcases hpEq with rfl | he
    · rfl
    · rw [he]; ring_nf

end
end Research.ThreeCell
