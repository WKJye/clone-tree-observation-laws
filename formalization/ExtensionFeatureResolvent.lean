import ExtensionTypedCycles
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-! E06-9 accessible feature matrices. Counting descendants can make a column
sum exceed one. Bounds on the accessible orbit suffice for the Green matrix. -/
namespace Research.FeatureCounts
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (T : Matrix I I ℝ) (u : I → ℝ)

def burden (n : ℕ) := (T^n) *ᵥ u

private theorem powers_pos (hT : ∀ i j, 0 ≤ T i j) (n : ℕ) (i j : I) : 0 ≤ (T^n) i j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih _ _) (hT _ _)

private theorem burden_pos (hT : ∀ i j, 0 ≤ T i j) (hu : ∀ i, 0 ≤ u i) (n : ℕ) (i : I) :
    0 ≤ burden T u n i := sum_nonneg fun j _ => mul_nonneg (powers_pos T hT n i j) (hu j)

theorem accessible_series (hT : ∀ i j, 0 ≤ T i j) (hu : ∀ i, 0 ≤ u i)
    (access : ∀ j, ∃ k, 0 < burden T u k j)
    (hs : ∀ i, Summable (fun n => burden T u n i)) (i j : I) :
    Summable (fun n : ℕ => (T^n) i j) := by
  obtain ⟨k,hk⟩ := access j
  have hshift : Summable (fun n => burden T u (n+k) i) := (summable_nat_add_iff k).mpr (hs i)
  apply (hshift.mul_right (burden T u k j)⁻¹).of_nonneg_of_le (fun n => powers_pos T hT n i j)
  intro n
  rw [← div_eq_mul_inv, le_div_iff₀ hk]
  have h : burden T u (n+k) i = ∑ l, (T^n) i l * burden T u k l := by
    simp only [burden, pow_add, ← mulVec_mulVec]
    rfl
  rw [h]
  exact single_le_sum (fun l _ => mul_nonneg (powers_pos T hT n i l) (burden_pos T u hT hu k l)) (mem_univ j)

def green : Matrix I I ℝ := fun i j => ∑' n : ℕ, (T^n) i j

theorem green_inverse (hs : ∀ i j, Summable (fun n : ℕ => (T^n) i j)) :
    green T = (1-T)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [sub_mul, one_mul]
  ext i j
  have each (l : I) : Summable (fun n : ℕ => T i l * (T^n) l j) := (hs l j).mul_left _
  have prod : (T * green T) i j = ∑' n : ℕ, (T^(n+1)) i j := by
    rw [Matrix.mul_apply]
    simp only [green, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun l _ => each l)]
    exact tsum_congr fun n => by rw [pow_succ', Matrix.mul_apply]
  have split := (hs i j).tsum_eq_zero_add
  rw [pow_zero] at split
  change (∑' n : ℕ, (T^n) i j) - (T*green T) i j = _
  rw [prod]
  linarith

/-- The inverse formula holds bin by bin for any observation weights, without a
one-step contraction assumption on T. -/
theorem terminal_count {J : Type*} (V : Matrix J I ℝ) (j : J)
    (hT : ∀ i k, 0 ≤ T i k) (hu : ∀ i, 0 ≤ u i)
    (access : ∀ i, ∃ n, 0 < burden T u n i)
    (hs : ∀ i, Summable (fun n => burden T u n i)) :
    (∑' n, (V *ᵥ burden T u n) j) = (V *ᵥ ((1-T)⁻¹ *ᵥ u)) j := by
  have hp := accessible_series T u hT hu access hs
  rw [← green_inverse T hp]
  have cells (i : I) : ∑' n, burden T u n i = (green T *ᵥ u) i := by
    unfold burden
    change (∑' n, ∑ k, (T^n) i k * u k) = ∑ k, (∑' n : ℕ, (T^n) i k) * u k
    rw [Summable.tsum_finsetSum (fun k _ => (hp i k).mul_right _)]
    simp only [tsum_mul_right]
  change (∑' n, ∑ i, V j i * burden T u n i) = ∑ i, V j i * (green T *ᵥ u) i
  rw [Summable.tsum_finsetSum (fun i _ => (hs i).mul_left _)]
  simp_rw [tsum_mul_left, cells]

/-- One uniform chance of absorption in each block gives a summable tail,
including the deterministic-absorption case with zero survival factor. -/
theorem block_survival {L : ℕ} [NeZero L] {c : ℝ} (hc : 0 ≤ c) (hlt : c < 1)
    (surv : ℕ → ℝ) (hs : ∀ n, 0 ≤ surv n) (hfirst : ∀ n < L, surv n ≤ 1)
    (hstep : ∀ n, surv (n+L) ≤ c * surv n) : Summable surv := by
  have geom : Summable (fun z : ℕ × Fin L => c ^ z.1) := by
    apply (summable_prod_of_nonneg (fun z => pow_nonneg hc z.1)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using (summable_geometric_of_lt_one hc hlt).mul_left (L : ℝ)
  have bound (k : ℕ) (r : Fin L) : surv (k*L+r.val) ≤ c^k := by
    induction k with
    | zero => simpa using hfirst r.val r.isLt
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, pow_succ']
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hc)
  have onPairs : Summable (fun z : ℕ × Fin L => surv ((Nat.divModEquiv L).symm z)) := by
    refine geom.of_nonneg_of_le ?_ ?_
    · exact fun z => hs _
    · intro z
      exact bound z.1 z.2
  exact (Nat.divModEquiv L).symm.summable_iff.mp onPairs

/-- The observable feature-count formula under a block absorption estimate. -/
theorem terminal_of_block {J : Type*} (V : Matrix J I ℝ) (j : J)
    {L : ℕ} [NeZero L] {c C : ℝ} (hc : 0 ≤ c) (hlt : c < 1)
    (surv : ℕ → ℝ) (hs : ∀ n, 0 ≤ surv n) (hfirst : ∀ n < L, surv n ≤ 1)
    (hstep : ∀ n, surv (n+L) ≤ c * surv n)
    (hT : ∀ i k, 0 ≤ T i k) (hu : ∀ i, 0 ≤ u i)
    (access : ∀ i, ∃ n, 0 < burden T u n i)
    (dom : ∀ n i, burden T u n i ≤ C * surv n) :
    (∑' n, (V *ᵥ burden T u n) j) = (V *ᵥ ((1-T)⁻¹ *ᵥ u)) j := by
  apply terminal_count T u V j hT hu access
  intro i
  exact ((block_survival hc hlt surv hs hfirst hstep).mul_left C).of_nonneg_of_le
    (fun n => burden_pos T u hT hu n i) (fun n => dom n i)

end
end Research.FeatureCounts
