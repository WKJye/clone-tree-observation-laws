import ExtensionAtomDecision
import Mathlib.Analysis.Matrix
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! E06-7 three-cell terminal law with any finite number of types. A path of
k return cycles enumerates every possibility for the surviving type; z marks
the returns in which the mutant newborn survives and the old cell dies. -/
namespace Research.ThreeCell.Typed
open Matrix Finset
open scoped NNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Model (I : Type*) [Fintype I] where
  birth : I → ℝ
  death : I → ℝ
  mutation : I → ℝ
  P : I → I → ℝ
  birth_nonneg : ∀ i, 0 ≤ birth i
  death_pos : ∀ i, 0 < death i
  mutation_range : ∀ i, 0 ≤ mutation i ∧ mutation i ≤ 1
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_sum : ∀ i, ∑ j, P i j = 1

variable (m : Model I)
def rate (i : I) := m.birth i + m.death i
def sameBirth (i : I) := m.birth i*(1-m.mutation i)/rate m i
def mutantBirth (i j : I) := m.birth i*m.mutation i*m.P i j/rate m i

def stay (i : I) := sameBirth m i * (m.death i / rate m i) +
  ∑ j, mutantBirth m i j * (m.death j / (rate m i + rate m j))
def gain (i j : I) := mutantBirth m i j * (m.death i / (rate m i+rate m j))
def cycles (z : ℝ) : Matrix I I ℝ := fun i j => (if i=j then stay m i else 0) + z*gain m i j
def fork (i : I) := ∑ j, mutantBirth m i j * (m.birth i * m.mutation i / (rate m i + rate m j))
def success (i : I) := sameBirth m i * (m.birth i/rate m i) +
  ∑ j, mutantBirth m i j * ((m.birth i + m.birth j)/(rate m i + rate m j))

omit [DecidableEq I] in
private theorem rate_pos (i : I) : 0 < rate m i :=
  add_pos_of_nonneg_of_pos (m.birth_nonneg _) (m.death_pos _)

omit [DecidableEq I] in
private theorem first_birth (i : I) : sameBirth m i + ∑ j, mutantBirth m i j = m.birth i / rate m i := by
  unfold sameBirth mutantBirth
  rw [← sum_div, ← mul_sum, m.P_sum, mul_one, ← add_div]
  congr 1
  ring

theorem cycle_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∀ i j, 0 ≤ cycles m z i j) ∧ ∀ i, ∑ j, cycles m z i j < 1 := by
  have hm (i j : I) : 0 ≤ mutantBirth m i j := div_nonneg
    (mul_nonneg (mul_nonneg (m.birth_nonneg _) (m.mutation_range _).1) (m.P_nonneg _ _)) (rate_pos m _).le
  have hs (i : I) : 0 ≤ sameBirth m i := div_nonneg
    (mul_nonneg (m.birth_nonneg _) (sub_nonneg.mpr (m.mutation_range _).2)) (rate_pos m _).le
  constructor
  · intro i j
    have h0 : 0 ≤ stay m i := add_nonneg (mul_nonneg (hs _) (div_nonneg (m.death_pos _).le (rate_pos m _).le))
      (sum_nonneg fun j _ => mul_nonneg (hm i j)
        (div_nonneg (m.death_pos _).le (add_pos (rate_pos m _) (rate_pos m _)).le))
    have h1 : 0 ≤ gain m i j := mul_nonneg (hm _ _) (div_nonneg (m.death_pos _).le
      (add_pos (rate_pos m _) (rate_pos m _)).le)
    unfold cycles; split_ifs <;> positivity
  · intro i
    have hsingle : sameBirth m i * (m.death i/rate m i) ≤ sameBirth m i :=
      mul_le_of_le_one_right (hs _) ((div_le_one (rate_pos m _)).mpr (le_add_of_nonneg_left (m.birth_nonneg i)))
    have htwo (j : I) : mutantBirth m i j * (m.death j/(rate m i+rate m j)) +
        z * gain m i j ≤ mutantBirth m i j := by
      have den := add_pos (rate_pos m i) (rate_pos m j)
      have bound : (m.death j+z*m.death i)/(rate m i+rate m j) ≤ 1 := by
        apply (div_le_one den).mpr
        unfold rate
        nlinarith [m.birth_nonneg i, m.birth_nonneg j, mul_le_of_le_one_left (m.death_pos i).le hz']
      convert mul_le_of_le_one_right (hm i j) bound using 1
      unfold gain
      ring
    have hsum := sum_le_sum (fun j (_ : j ∈ univ) => htwo j)
    have hf := first_birth m i
    have hlt : m.birth i / rate m i < 1 :=
      (div_lt_one (rate_pos m _)).mpr (lt_add_of_pos_right _ (m.death_pos _))
    simp only [cycles, sum_add_distrib, sum_ite_eq, mem_univ, if_true, stay] at *
    linarith

private theorem geometric_matrix (C : Matrix I I ℝ) (hn : ∀ i j, 0 ≤ C i j)
    (h : ∀ i, ∑ j, C i j < 1) : HasSum (fun k : ℕ => C^k) (1-C)⁻¹ := by
  letI := Matrix.linftyOpNormedRing (n := I) (α := ℝ)
  have hnorm : ‖C‖ < 1 := by
    rw [Matrix.linfty_opNorm_def]
    change (univ.sup fun i => ∑ j, ‖C i j‖₊) < (1 : ℝ≥0)
    apply (Finset.sup_lt_iff (by norm_num)).mpr
    intro i _
    change (∑ j, ‖C i j‖₊) < (1 : ℝ≥0)
    exact_mod_cast (by simpa [Real.norm_eq_abs, abs_of_nonneg, hn] using h i :
      (∑ j, (‖C i j‖₊ : ℝ)) < 1)
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hasSum_geom_series_inverse C hnorm

/-- Matrix powers sum every typed sequence of returns without a cutoff. -/
theorem return_resolvent {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    HasSum (fun k : ℕ => (cycles m z)^k) (1-cycles m z)⁻¹ :=
  geometric_matrix _ (cycle_bounds m hz hz').1 (cycle_bounds m hz hz').2

theorem terminal_series {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (w : I → ℝ) (i : I) :
    HasSum (fun k : ℕ => ∑ j, ((cycles m z)^k) i j * w j)
      (∑ j, ((1-cycles m z)⁻¹) i j * w j) := by
  have h := return_resolvent m hz hz'
  have each (j : I) : HasSum (fun k : ℕ => ((cycles m z)^k) i j * w j)
      (((1-cycles m z)⁻¹) i j * w j) := by
    let ev : Matrix I I ℝ →+ ℝ := { toFun := fun C => C i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact (h.map ev ((continuous_apply j).comp (continuous_apply i))).mul_right _
  exact hasSum_sum fun j _ => each j

/-- Conditional probability generating function for the positive score atoms.
At z=1 the numerator is the probability of a positive score. -/
theorem conditional_fork_series {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (i : I) :
    (∑' k : ℕ, ∑ j, ((cycles m z)^k) i j * fork m j) /
      (∑' k : ℕ, ∑ j, ((cycles m 1)^k) i j * success m j) =
    (∑ j, ((1-cycles m z)⁻¹) i j * fork m j) /
      (∑ j, ((1-cycles m 1)⁻¹) i j * success m j) := by
  rw [(terminal_series m hz hz' _ _).tsum_eq,
    (terminal_series m zero_le_one le_rfl _ _).tsum_eq]

/-- A complete return word is a sequence of stays (none) and mutant survivals
(some j). Its unique run-length encoding records how many stays precede each
type change and how many stays precede terminal success. -/
def unpack : List (ℕ × I) → ℕ → List (Option I)
  | [], t => List.replicate t none
  | (n,j)::rs, t => List.replicate n none ++ some j :: unpack rs t

def pack : List (Option I) → List (ℕ × I) × ℕ
  | [] => ([], 0)
  | some j :: w => ((0,j)::(pack w).1,(pack w).2)
  | none :: w => match pack w with
    | ([],t) => ([], t+1)
    | ((n,j)::rs,t) => ((n+1,j)::rs,t)

omit [Fintype I] [DecidableEq I] in
theorem unpack_pack (w : List (Option I)) : unpack (pack w).1 (pack w).2 = w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j with
    | some j => simpa [pack, unpack] using congrArg (List.cons (some j)) ih
    | none =>
      generalize he : pack w = rt at ih ⊢
      rcases rt with ⟨rs,t⟩
      cases rs with
      | nil => simpa [pack, he, unpack, List.replicate_succ] using congrArg (List.cons none) ih
      | cons a rs => rcases a with ⟨n,j⟩; simpa [pack, he, unpack, List.replicate_succ] using congrArg (List.cons none) ih

omit [Fintype I] [DecidableEq I] in
private theorem pack_stays (t : ℕ) : pack (List.replicate t (none : Option I)) = ([],t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, pack, ih]

omit [Fintype I] [DecidableEq I] in
private theorem pack_prefix (n : ℕ) (j : I) (w : List (Option I)) :
    pack (List.replicate n none ++ some j :: w) = ((n,j)::(pack w).1,(pack w).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pack, ih]

omit [Fintype I] [DecidableEq I] in
theorem pack_unpack (rs : List (ℕ × I)) (t : ℕ) : pack (unpack rs t) = (rs,t) := by
  induction rs with
  | nil => exact pack_stays t
  | cons a rs ih => rcases a with ⟨n,j⟩; simp [unpack, pack_prefix, ih]

/-- Conditional weights of complete return words, before normalization by
the probability of a terminal success. -/
def wordWeight (w : I → ℝ) : I → List (Option I) → ℝ
  | i, [] => w i
  | i, none :: xs => stay m i * wordWeight w i xs
  | i, some j :: xs => gain m i j * wordWeight w j xs

omit [DecidableEq I] in
theorem weight_stays (w : I → ℝ) (i : I) (n : ℕ) (tail : List (Option I)) :
    wordWeight m w i (List.replicate n none ++ tail) = stay m i ^ n * wordWeight m w i tail := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, wordWeight, ih, pow_succ]; ring

def prefixSum (w : I → ℝ) : ℕ → I → ℝ
  | 0,i => ∑' n : ℕ, stay m i ^ n * w i
  | d+1,i => ∑' n : ℕ, stay m i ^ n * ∑ j, gain m i j * prefixSum w d j

def jump : Matrix I I ℝ := fun i j => gain m i j / (1-stay m i)
def afterStays (w : I → ℝ) (i : I) := w i / (1-stay m i)

private theorem stay_range (i : I) : 0 ≤ stay m i ∧ stay m i < 1 := by
  obtain ⟨hp,hr⟩ := cycle_bounds m (z := 0) le_rfl zero_le_one
  exact ⟨by simpa [cycles] using hp i i, by simpa [cycles] using hr i⟩

theorem depth_series (w : I → ℝ) (d : ℕ) :
    prefixSum m w d = (jump m)^d *ᵥ afterStays m w := by
  funext i
  induction d generalizing i with
  | zero =>
    rw [prefixSum, tsum_mul_right, tsum_geometric_of_lt_one (stay_range m i).1 (stay_range m i).2,
      pow_zero, one_mulVec]
    unfold afterStays; ring
  | succ d ih =>
    rw [prefixSum, tsum_mul_right, tsum_geometric_of_lt_one (stay_range m i).1 (stay_range m i).2,
      pow_succ', ← mulVec_mulVec]
    simp_rw [ih]
    change _ = ∑ j, (gain m i j / (1-stay m i)) * _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

/-- Equality of the first K+K' conditional positive atoms suffices for every
depth of the typed run-length law. Includes ties and redundant hidden states. -/
theorem depth_law_test {J : Type*} [Fintype J] [DecidableEq J] (v : Model J)
    (i : I) (j : J) (w : I → ℝ) (w' : J → ℝ) :
    (∀ d : ℕ, prefixSum m w d i = prefixSum v w' d j) ↔
      ∀ d < Fintype.card I+Fintype.card J, prefixSum m w d i = prefixSum v w' d j := by
  simp_rw [depth_series]
  exact Research.ThreeCell.finite_founder_atom_test (jump m) (jump v) i j
    (afterStays m w) (afterStays v w')

end
end Research.ThreeCell.Typed
