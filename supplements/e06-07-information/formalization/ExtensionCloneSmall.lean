import ExtensionCloneBirth

/-! Finite laws on the actual clone tree for the first nontrivial population. -/
namespace Research.Evolution.Shape
open ExtensionExtrema Finset
noncomputable section

theorem tip_zero (a : ℕ) : (tip a).tree.score = 0 := (score_zero _).2 (by simp [good])

theorem single_zero (a b : ℕ) : (unary a (tip b)).tree.score = 0 :=
  (score_zero _).2 (by simp [good])

theorem double_zero (a b c : ℕ) : (unary a (unary b (tip c))).tree.score = 0 :=
  (score_zero _).2 (by simp [good])

theorem sister_score : (split 0 0 ![tip 0, tip 0]).tree.score = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hc : (![tip 0, tip 0] : Fin (0+2) → Shape) = fun _ => tip 0 := by
    funext i; fin_cases i <;> rfl
  rw [hc]
  norm_num [tree, CloneTree.score, CloneTree.num, CloneTree.den, CloneTree.mass,
    CloneTree.h, Fin.sum_univ_two, hlog]

/-- Complete score distribution with three extant cells, for any payoff
(including CDFs, moments, and randomized rejection probabilities). -/
theorem three_cell_law (p : ℝ) (F : ℝ → ℝ) :
    treeMean p 2 (fun t => F t.tree.score) =
    (1-p^2/2)*F 0 + (p^2/2)*F 1 := by
  norm_num [treeMean, nextMean, parentSum, cells, tip_zero, single_zero, double_zero, sister_score]
  ring

theorem three_cell_variance (p : ℝ) :
    treeMean p 2 (fun t => t.tree.score^2) - (treeMean p 2 (fun t => t.tree.score))^2 =
      (p^2/2)*(1-p^2/2) := by
  rw [three_cell_law p (fun z => z^2), three_cell_law p (fun z : ℝ => z)]
  simp; ring

end
end Research.Evolution.Shape
