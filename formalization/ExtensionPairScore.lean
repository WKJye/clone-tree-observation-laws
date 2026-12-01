import ExtensionCloneEntropy

/-! E06-9, exact two-cell sampling identity. An address lists child indices
on the original clonal tree. The projection keeps the ancestral root and
every traversed unary ancestor, including ancestors of zero own mass. -/
namespace Research.Observed.Pair
open ExtensionExtrema ExtensionExtrema.CloneTree Finset
noncomputable section

def tip (m : ℝ) : CloneTree := .node m 0 Fin.elim0
def up (m : ℝ) (t : CloneTree) : CloneTree := .node m 1 (fun _ => t)
def fork (l r : CloneTree) : CloneTree := .node 0 2 ![l, r]

def branch : ℕ → CloneTree
  | 0 => tip 1
  | n+1 => up 0 (branch n)

@[simp] theorem tip_vals (m : ℝ) :
    (tip m).mass = m ∧ (tip m).den = 0 ∧ (tip m).num = 0 := by
  simp [tip, mass, den, num, h]

@[simp] theorem up_vals (m : ℝ) (t : CloneTree) :
    (up m t).mass = m+t.mass ∧ (up m t).den = t.mass+t.den ∧ (up m t).num = t.num := by
  simp [up, mass, den, num]

@[simp] theorem branch_vals (n : ℕ) :
    (branch n).mass = 1 ∧ (branch n).den = n ∧ (branch n).num = 0 := by
  induction n with
  | zero => simp [branch,tip_vals]
  | succ n ih =>
    obtain ⟨hm,hd,hn⟩ := up_vals 0 (branch n)
    simp [branch,hm,hd,hn,ih,Nat.cast_succ,add_comm]

theorem fork_vals (a b : ℕ) :
    (fork (branch a) (branch b)).mass = 2 ∧
    (fork (branch a) (branch b)).den = 2+a+b ∧ (fork (branch a) (branch b)).num = 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  simp [fork, mass, den, num, Fin.sum_univ_two, (branch_vals a).1, (branch_vals b).1,
    (branch_vals a).2, (branch_vals b).2, h, hlog, add_assoc]
  constructor
  · ring
  · constructor
    · ring
    · field_simp; norm_num

/-- Minimal rooted subtree induced by the sampled cells. When both addresses
coincide they contribute two units to the same clone. -/
def project : List ℕ → List ℕ → CloneTree
  | [], [] => tip 2
  | [], _::bs => up 1 (branch bs.length)
  | _::as, [] => up 1 (branch as.length)
  | a::as,b::bs => if a=b then up 0 (project as bs) else fork (branch as.length) (branch bs.length)

def separated : List ℕ → List ℕ → Bool
  | [],_ | _,[] => false
  | a::as,b::bs => if a=b then separated as bs else true

theorem separated_iff (a b : List ℕ) :
    separated a b = true ↔ ¬ a <+: b ∧ ¬ b <+: a := by
  induction a generalizing b with
  | nil => simp [separated]
  | cons a as ih =>
    cases b with
    | nil => simp [separated]
    | cons b bs =>
      by_cases he : a=b
      · subst b; simp [separated, ih]
      · simp [separated, he, Ne.symm he, List.cons_prefix_cons]

theorem projected_values (a b : List ℕ) :
    (project a b).mass = 2 ∧ (project a b).den = (a.length : ℝ)+b.length ∧
    (project a b).num = (if separated a b then 2 else 0) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [project, separated, tip_vals]
    | cons b bs =>
      have hh := up_vals 1 (branch bs.length)
      simp_all [project, separated, branch_vals, Nat.cast_succ, add_comm]
      norm_num
  | cons a as ih =>
    cases b with
    | nil =>
      have hh := up_vals 1 (branch as.length)
      simp_all [project, separated, branch_vals, Nat.cast_succ, add_comm]
      norm_num
    | cons b bs =>
      by_cases he : a=b
      · have hh := up_vals 0 (project as bs)
        specialize ih bs
        simp_all [project, separated, Nat.cast_succ]; ring
      · have hh := fork_vals as.length bs.length
        simp_all [project, separated, Nat.cast_succ]; ring

/-- Nonzero precisely on incomparable detected clonal addresses, where the
score is two divided by their total original depth. -/
theorem score_two_cells (a b : List ℕ) :
    (project a b).score = if ¬ a <+: b ∧ ¬ b <+: a then 2/((a.length : ℝ)+b.length) else 0 := by
  simp only [score, (projected_values a b).2.1, (projected_values a b).2.2, separated_iff]
  split <;> simp_all

end
end Research.Observed.Pair
