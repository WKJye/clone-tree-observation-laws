import ExtensionConditionalHit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! E06-7. A marked event records the parent/death type, population before the
event, channel multiplicity/probability, and waiting time.  These joint
densities include the recorded times and all specified marks. -/
namespace Research.MarkedHistory
open Finset MeasureTheory
noncomputable section
variable {I : Type*} [Fintype I]

structure Event (I : Type*) where
  counts : I → ℕ
  type : I
  born : Bool
  factor : ℝ
  wait : ℝ

def rate (b d : I → ℝ) (e : Event I) := ∑ i, (e.counts i : ℝ)*(b i+d i)
def channel (b d : I → ℝ) (e : Event I) := e.factor * (if e.born then b e.type else d e.type)
def density (timed : Bool) (b d : I → ℝ) (e : Event I) :=
  channel b d e * (if timed then Real.exp (-rate b d e*e.wait) else (rate b d e)⁻¹)
def word (timed : Bool) (b d : I → ℝ) (h : List (Event I)) := (h.map (density timed b d)).prod

private theorem word_cons (timed : Bool) (b d : I → ℝ) (e : Event I) (h : List (Event I)) :
    word timed b d (e::h) = density timed b d e * word timed b d h := rfl

theorem swap_word (timed : Bool) (b d : I → ℝ) {q : ℝ}
    (ratio : ∀ i, d i=q*b i) (h : List (Event I)) :
    word timed d b h * q^(h.countP fun e => !e.born) =
      q^(h.countP fun e => e.born) * word timed b d h := by
  induction h with
  | nil => simp [word]
  | cons e h ih =>
    have rates : rate d b e = rate b d e := by simp only [rate,add_comm]
    rw [word_cons,word_cons]
    cases ea : e.born
    · have changeRate : density timed b d e = q*density timed d b e := by
        simp only [density,rates,channel,ea,Bool.false_eq_true,↓reduceIte,ratio]
        ring
      simp only [List.countP_cons,ea,Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_succ]
      rw [changeRate]
      linear_combination q*density timed d b e*ih
    · have changeRate : density timed d b e = q*density timed b d e := by
        simp only [density,rates,channel,ea,↓reduceIte,ratio]
        ring
      simp only [List.countP_cons,ea,Bool.not_true,Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_succ]
      rw [changeRate]
      linear_combination q*density timed b d e*ih

theorem swap_success (timed : Bool) (b d : I → ℝ) {q : ℝ} (hq : 0<q)
    (ratio : ∀ i, d i=q*b i) (h : List (Event I)) (gain : ℕ)
    (net : (h.countP fun e => e.born)=(h.countP fun e => !e.born)+gain) :
    word timed d b h = q^gain*word timed b d h := by
  have eq := swap_word timed b d ratio h
  rw [net,pow_add] at eq
  apply mul_right_cancel₀ (pow_ne_zero _ hq.ne')
  linear_combination eq

theorem order_scale (b d : I → ℝ) {c : ℝ} (hc : c ≠ 0) (h : List (Event I)) :
    word false (fun i => c*b i) (fun i => c*d i) h = word false b d h := by
  have eq (e : Event I) : rate (fun i => c*b i) (fun i => c*d i) e = c*rate b d e := by
    simp only [rate, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have each (e : Event I) : density false (fun i => c*b i) (fun i => c*d i) e =
      density false b d e := by
    by_cases hz : rate b d e = 0
    · simp [density,eq,hz]
    · cases he : e.born <;> simp [density,channel,he,eq] <;> field_simp [hc,hz] <;> ring
  unfold word
  rw [funext each]

/-- On a successful-history space with any common reference measure, the
probability of each observable event is unchanged by swapping the two rates. -/
theorem conditional_history {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (timed : Bool) (b d : I → ℝ) {q : ℝ} (hq : 0<q) (ratio : ∀ i, d i=q*b i)
    (history : Ω → List (Event I)) (gain : ℕ)
    (net : ∀ ω, ((history ω).countP fun e => e.born)=
      ((history ω).countP fun e => !e.born)+gain) (A : Set Ω) :
    (∫ ω in A, word timed d b (history ω) ∂μ)/(∫ ω, word timed d b (history ω) ∂μ) =
    (∫ ω in A, word timed b d (history ω) ∂μ)/(∫ ω, word timed b d (history ω) ∂μ) := by
  simp_rw [swap_success timed b d hq ratio _ gain (net _)]
  rw [integral_const_mul,integral_const_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hq.ne')

end
end Research.MarkedHistory
