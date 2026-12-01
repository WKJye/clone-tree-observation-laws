import ExtensionObserved
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! E06-7. Construct interior typed histories for every type and mixed edge.
At the penultimate layer the common conditioning denominator can then be
cancelled, even when two different mutation edges are never present together. -/
namespace Research.HistoryReach
open Finset
variable {I : Type*} [DecidableEq I]

/-- A live population is ordered only to keep track of an individual being
removed. Every rule below denotes an event of positive original rate. -/
inductive Reach (E : I → I → Prop) (f : I) (N : ℕ) : List I → Prop
  | founder : Reach E f N [f]
  | clone {s i} : Reach E f N s → i ∈ s → s.length+1<N → Reach E f N (i::s)
  | mutant {s i j} : Reach E f N s → i ∈ s → E i j → s.length+1<N → Reach E f N (j::s)
  | death {s i} : Reach E f N s → i ∈ s → s.erase i ≠ [] → Reach E f N (s.erase i)

theorem singleton {E : I → I → Prop} {f i : I} {N : ℕ} (hN : 3 ≤ N)
    (a : Relation.ReflTransGen E f i) : Reach E f N [i] := by
  induction a with
  | refl => exact .founder
  | @tail i j _ he ih =>
    have m : Reach E f N [j,i] := .mutant ih (by simp) he (by simp; omega)
    have rem : [j,i].erase i = [j] := by by_cases h : i=j <;> simp [h,Ne.symm]
    rw [← rem]
    apply Reach.death m (by simp)
    simp [rem]

private theorem fill {E : I → I → Prop} {f i : I} {N : ℕ} {s : List I}
    (start : Reach E f N s) (hi : i ∈ s) (k : ℕ) (hk : k+s.length<N) :
    Reach E f N (List.replicate k i ++ s) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact .clone (ih (by omega)) (by simp [hi]) (by simp; omega)

theorem penultimate {E : I → I → Prop} {f : I} {N : ℕ} (hN : 3 ≤ N)
    (all : ∀ i, Relation.ReflTransGen E f i) (i : I) :
    ∃ s, Reach E f N s ∧ s.length = N-1 ∧ i ∈ s := by
  refine ⟨_,fill (singleton hN (all i)) (i:=i) (by simp) (N-2) (by simp; omega), ?_, ?_⟩
  · simp; omega
  · simp

theorem mixed_penultimate {E : I → I → Prop} {f : I} {N : ℕ} (hN : 3 ≤ N)
    (all : ∀ i, Relation.ReflTransGen E f i) {i j : I} (he : E i j) :
    ∃ s, Reach E f N s ∧ s.length=N-1 ∧ i∈s ∧ j∈s := by
  have m : Reach E f N [j,i] := .mutant (singleton hN (all i)) (by simp) he (by simp; omega)
  refine ⟨_,fill m (i:=i) (by simp) (N-3) (by simp; omega), ?_, ?_, ?_⟩
  · simp; omega
  · simp
  · simp

/-- Equality of the conditioned birth intensities on the actually reachable
penultimate populations determines one multiplier common to all birth channels.
The two hitting probabilities H and H' may differ at every population. -/
theorem common_multiplier {J : Type*} [Fintype J]
    {E : I → I → Prop} {f : I} {N : ℕ} (hN : 3 ≤ N)
    (all : ∀ i, Relation.ReflTransGen E f i) (a a' : I → J → ℝ)
    (positive : ∀ i, 0 < ∑ j, a i j) (H H' : List I → ℝ)
    (pos : ∀ s, Reach E f N s → s.length=N-1 → 0 < H s ∧ 0 < H' s)
    (obs : ∀ s, Reach E f N s → s.length=N-1 → ∀ i ∈ s, ∀ j,
      (s.count i : ℝ)*a' i j/H' s = (s.count i : ℝ)*a i j/H s) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, a' i j = t*a i j := by
  let r (i : I) := (∑ j, a' i j)/(∑ j, a i j)
  have row {s : List I} (hr : Reach E f N s) (hl : s.length=N-1) {i : I} (hi : i ∈ s) :
      (∀ j, a' i j = (H' s/H s)*a i j) ∧ r i = H' s/H s := by
    obtain ⟨p,q⟩ := pos s hr hl
    have pc : (s.count i : ℝ) ≠ 0 := by exact_mod_cast (List.count_pos_iff.mpr hi).ne'
    have h j := obs s hr hl i hi j
    have individually (j : J) : a' i j = (H' s/H s)*a i j := by
      have eq := h j
      field_simp [p.ne',q.ne',pc] at eq ⊢
      exact mul_left_cancel₀ pc (by linear_combination eq)
    refine ⟨individually,?_⟩
    simp only [r,individually, ← mul_sum]
    field_simp [(positive i).ne',p.ne']
    ring
  have same {i j} (edge : E i j) : r i = r j := by
    obtain ⟨s,hr,hl,hi,hj⟩ := mixed_penultimate hN all edge
    exact (row hr hl hi).2.trans (row hr hl hj).2.symm
  have connected (i : I) : r f = r i := by
    induction all i with
    | refl => rfl
    | tail _ e ih => exact ih.trans (same e)
  obtain ⟨s,hr,hl,hf⟩ := penultimate hN all f
  refine ⟨r f,?_,?_⟩
  · rw [(row hr hl hf).2]
    exact div_pos (pos s hr hl).2 (pos s hr hl).1
  · intro i j
    obtain ⟨s,hr,hl,hi⟩ := penultimate hN all i
    rw [connected i, (row hr hl hi).2]
    exact (row hr hl hi).1 j

/-- The same-clone and the new-clone channels are observed separately,
including a new clone with the parent's own type. -/
def birthChannel (b u : I → ℝ) (P : I → I → ℝ) (i : I) : Option I → ℝ
  | none => b i * (1-u i)
  | some j => b i * u i * P i j

omit [DecidableEq I] in
theorem channel_total [Fintype I] (b u : I → ℝ) (P : I → I → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (i : I) :
    ∑ j, birthChannel b u P i j = b i := by
  simp [Fintype.sum_option, birthChannel, ← mul_sum, hP]
  ring

omit [DecidableEq I] in
theorem mutation_identified [Fintype I] (b u b' u' : I → ℝ) (P P' : I → I → ℝ)
    (hb : ∀ i, 0<b i) (hu : ∀ i, 0<u i) {t : ℝ} (ht : 0<t)
    (hP : ∀ i, ∑ j,P i j=1) (hP' : ∀ i, ∑ j,P' i j=1)
    (h : ∀ i j, birthChannel b' u' P' i j = t*birthChannel b u P i j) :
    (∀ i, b' i=t*b i) ∧ u'=u ∧ P'=P := by
  have bEq (i : I) : b' i=t*b i := by
    have e : (∑ j, birthChannel b' u' P' i j) = ∑ j, t*birthChannel b u P i j :=
      Finset.sum_congr rfl (fun j _ => h i j)
    simpa only [channel_total _ _ _ hP' i, ← mul_sum, channel_total _ _ _ hP i] using e
  have uEq (i : I) : u' i=u i := by
    have e := h i none
    simp only [birthChannel,bEq] at e
    have : 1-u' i=1-u i := mul_left_cancel₀ (mul_ne_zero ht.ne' (hb i).ne') (by linear_combination e)
    linarith
  refine ⟨bEq,funext uEq,?_⟩
  funext i j
  have e := h i (some j)
  simp only [birthChannel,bEq,uEq] at e
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht.ne' (hb i).ne') (hu i).ne')
    (by linear_combination e)

/-- Equality of the two conditional channel intensities on a birth-and-death
loop identifies the inverse multiplier for deaths; hitting factors cancel. -/
theorem loop_death {b b' d d' u t h1 h2 k1 k2 : ℝ}
    (hb : 0<b) (hu : u<1) (ht : 0<t) (h1p : 0<h1) (h2p : 0<h2)
    (k1p : 0<k1) (k2p : 0<k2) (birth : b'=t*b)
    (out : b'*(1-u)*k2/k1 = b*(1-u)*h2/h1)
    (back : 2*d'*k1/k2 = 2*d*h1/h2) : d'=d/t := by
  have eq := congrArg₂ (· * ·) out back
  rw [birth] at eq
  field_simp [h1p.ne', h2p.ne', k1p.ne', k2p.ne'] at eq
  apply (eq_div_iff ht.ne').mpr
  have posu : 0 < 1-u := sub_pos.mpr hu
  have p : (1-u)*b*h1*h2*k1*k2 > 0 := by positivity
  apply mul_right_cancel₀ p.ne'
  linear_combination eq / 2

omit [DecidableEq I] in
/-- With observed clocks the common multipliers leave just identity and the
simultaneous birth/death interchange at a common ratio. -/
theorem clock_cases (b d b' d' : I → ℝ) {t : ℝ} (ht : 0<t)
    (birth : ∀ i, b' i=t*b i) (death : ∀ i, d' i=d i/t)
    (clock : ∀ i, b' i+d' i=b i+d i) :
    (b'=b ∧ d'=d) ∨ (∃ q : ℝ, 0<q ∧ (∀ i, d i=q*b i) ∧ b'=d ∧ d'=b) := by
  have e := (Research.Observed.all_clocks_iff b d ht.ne').mp (fun i => by
    rw [← birth,← death,clock])
  rcases e with one|swap
  · subst t
    exact Or.inl ⟨funext fun i => by simp [birth],funext fun i => by simp [death]⟩
  · right
    exact ⟨t,ht,swap,funext fun i => by rw [birth,swap],funext fun i => by
      rw [death,swap]; field_simp⟩

/-- Hitting probabilities cancel around the two-event loop seen under
conditioning. The denominators here are the total intensities of the two
successive transient populations. -/
theorem conditioned_loop (a b r s h k : ℝ) (hp : h≠0) (kp : k≠0) :
    (a*k/h/r)*(b*h/k/s) = (a/r)*(b/s) := by
  by_cases hr : r=0
  · simp [hr]
  by_cases hs : s=0
  · simp [hs]
  field_simp
  ring

omit [DecidableEq I] in
/-- The homogeneous and mixed two-jump loop probabilities, after the common
birth multiplier has been read from the penultimate layer, identify the
unclocked model up to a common time scale and the simultaneous interchange. -/
theorem order_cases (E : I → I → Prop) (f : I)
    (reach : ∀ i, Relation.ReflTransGen E f i)
    (b d b' d' : I → ℝ) (hb : ∀ i, 0<b i) (hd : ∀ i, 0<d i)
    (hd' : ∀ i, 0<d' i) {t : ℝ} (ht : 0<t) (birth : ∀ i, b' i=t*b i)
    (same : ∀ i, b' i*d' i/(b' i+d' i)^2=b i*d i/(b i+d i)^2)
    (mixed : ∀ i j, E i j →
      b' i*d' j/((b' i+d' i)*((b' i+d' i)+(b' j+d' j))) =
        b i*d j/((b i+d i)*((b i+d i)+(b j+d j)))) :
    (∃ c : ℝ, 0<c ∧ (∀ i, b' i=c*b i) ∧ ∀ i, d' i=c*d i) ∨
    (∃ q c : ℝ, 0<q ∧ 0<c ∧ (∀ i, d i=q*b i) ∧
      (∀ i, b' i=c*d i) ∧ ∀ i, d' i=c*b i) := by
  let R (i : I) := b i+d i
  let R' (i : I) := b' i+d' i
  let z (i : I) := R' i/(t*R i)
  have rp i : 0<R i := add_pos (hb i) (hd i)
  have sp i : 0<R' i := add_pos (by rw [birth]; exact mul_pos ht (hb i)) (hd' i)
  have zp i : 0<z i := div_pos (sp i) (mul_pos ht (rp i))
  have rate i : R' i=t*R i*z i := by
    simp only [z]; field_simp [ht.ne',(rp i).ne']
  have deaths i : d' i=t*(z i)^2*d i := by
    have e := same i
    change b' i*d' i/(R' i)^2=b i*d i/(R i)^2 at e
    rw [birth,rate] at e
    field_simp [ht.ne',(rp i).ne',(zp i).ne'] at e
    apply mul_left_cancel₀ (show (t*b i*(R i)^2) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero ht.ne' (hb i).ne') (pow_ne_zero _ (rp i).ne'))
    linear_combination e
  have link {i j} (he : E i j) : z i=z j := by
    have e := mixed i j he
    change b' i*d' j/(R' i*(R' i+R' j))=b i*d j/(R i*(R i+R j)) at e
    have nz := (add_pos (sp i) (sp j)).ne'
    have n0 := (add_pos (rp i) (rp j)).ne'
    field_simp [(rp i).ne',(sp i).ne',nz,n0] at e
    rw [birth,deaths,rate,rate] at e
    apply Research.Observed.mixed_cycle_ratio (zp i) (zp j) (rp i) (rp j)
    rw [← mul_div_assoc]
    apply (eq_div_iff n0).mpr
    apply mul_left_cancel₀ (show (t^2*b i*d j*R i) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht.ne') (hb i).ne') (hd j).ne') (rp i).ne')
    linear_combination e
  have const (i : I) : z f=z i := by
    induction reach i with
    | refl => rfl
    | tail _ h ih => exact ih.trans (link h)
  have roots i : (z f-1)*(d i*z f-b i)=0 := by
    have eq := rate i
    change b' i+d' i=t*(b i+d i)*z i at eq
    rw [birth,deaths,← const] at eq
    apply mul_left_cancel₀ ht.ne'
    linear_combination eq
  by_cases one : z f=1
  · left
    exact ⟨t,ht,birth,fun i => by simp [deaths,← const i,one]⟩
  · have swap i : d i*z f=b i := by
      have := (mul_eq_zero.mp (roots i)).resolve_left (sub_ne_zero.mpr one)
      linarith
    right
    refine ⟨(z f)⁻¹,t*z f,inv_pos.mpr (zp f),mul_pos ht (zp f),?_,?_,?_⟩
    · intro i
      rw [← swap i]; field_simp [(zp f).ne']
    · intro i
      rw [birth,← swap]; ring
    · intro i
      rw [deaths,← const i,← swap]; ring

end Research.HistoryReach
