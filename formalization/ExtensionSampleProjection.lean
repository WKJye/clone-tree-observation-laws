import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! E06-9. Classify ordered samples from a birth event pathwise, for any number
of slots. The type of an old cell is X and the unique newborn is none. -/
namespace Research.SampleProjection
open Function Finset
noncomputable section
variable {S X : Type*}

/-- Slots retained when the newborn occupies q. -/
abbrev Rest (q : S) := {s : S // s ≠ q}

def oldTuple (f : S ↪ X) : S ↪ Option X :=
  f.trans ⟨Option.some, Option.some_injective _⟩

def insertBaby (q : S) (f : Rest q ↪ X) : S ↪ Option X := by
  classical
  refine ⟨fun s => if h : s=q then none else some (f ⟨s,h⟩), ?_⟩
  intro i j eq
  dsimp only at eq
  by_cases hi : i=q <;> by_cases hj : j=q <;> simp_all

@[simp] theorem insertBaby_self (q : S) (f : Rest q ↪ X) : insertBaby q f q = none := by
  classical
  simp [insertBaby]

@[simp] theorem insertBaby_other (q : S) (f : Rest q ↪ X) (s : Rest q) :
    insertBaby q f s = some (f s) := by
  classical
  simp [insertBaby, s.property]

def decode : ((S ↪ X) ⊕ (Σ q : S, Rest q ↪ X)) → (S ↪ Option X)
  | .inl f => oldTuple f
  | .inr ⟨q,f⟩ => insertBaby q f

theorem decode_bijective : Bijective (decode (S := S) (X := X)) := by
  classical
  constructor
  · rintro (a | ⟨q,f⟩) (b | ⟨p,g⟩) eq
    · congr 1
      ext s
      exact Option.some.inj (congrArg (fun h : S ↪ Option X => h s) eq)
    · have h : some (a p) = insertBaby p g p := congrArg (fun h : S ↪ Option X => h p) eq
      simp at h
    · have h : insertBaby q f q = some (b q) := congrArg (fun h : S ↪ Option X => h q) eq
      simp at h
    · have h : insertBaby p g q = none := by
        rw [← show insertBaby q f = insertBaby p g from eq, insertBaby_self]
      have hp : q=p := (insertBaby p g).injective (h.trans (insertBaby_self p g).symm)
      subst p
      have hf : f=g := by
        ext s
        have he : insertBaby q f s = insertBaby q g s :=
          congrArg (fun h : S ↪ Option X => h s) eq
        simpa using he
      rw [hf]
  · intro t
    by_cases hn : ∃ q, t q = none
    · obtain ⟨q,hq⟩ := hn
      have hex (s : Rest q) : ∃ x, t s = some x := by
        cases he : t s with
        | none => exact (s.property (t.injective (he.trans hq.symm))).elim
        | some x => exact ⟨x,rfl⟩
      let f : Rest q ↪ X := ⟨fun s => (hex s).choose, by
        intro s z he
        apply Subtype.ext
        exact t.injective (((hex s).choose_spec.trans (congrArg some he)).trans
          (hex z).choose_spec.symm)⟩
      refine ⟨.inr ⟨q,f⟩, ?_⟩
      apply Function.Embedding.ext; intro s
      by_cases h : s=q
      · subst s; exact (insertBaby_self q f).trans hq.symm
      · exact (insertBaby_other q f ⟨s,h⟩).trans (hex ⟨s,h⟩).choose_spec.symm
    · have hex (s : S) : ∃ x, t s = some x := by
        cases he : t s with
        | none => exact (hn ⟨s,he⟩).elim
        | some x => exact ⟨x,rfl⟩
      let f : S ↪ X := ⟨fun s => (hex s).choose, by
        intro s z he
        exact t.injective (((hex s).choose_spec.trans (congrArg some he)).trans
          (hex z).choose_spec.symm)⟩
      refine ⟨.inl f, ?_⟩
      apply Function.Embedding.ext; intro s
      exact (hex s).choose_spec.symm

/-- A parent outside the selected old cells occupies exactly one auxiliary slot. -/
def parentCases (f : S ↪ X) : S ⊕ ↥(Set.range f)ᶜ ≃ X := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

/-- Weighted birth recursion for arbitrary tuple payoffs, including indicators
of any terminal restricted tree. A selected old parent uses r-1 slots, an
unselected one is encoded by the retained tuple plus one auxiliary old slot. -/
theorem birth_count [Fintype S] [Fintype X] [DecidableEq S] [DecidableEq X]
    (W : X → (S ↪ Option X) → ℝ) :
    ∑ t, ∑ p, W p t =
      (∑ f : S ↪ X, ∑ p, W p (oldTuple f)) +
      ∑ q : S, ∑ f : Rest q ↪ X,
        ((∑ s : Rest q, W (f s) (insertBaby q f)) +
          ∑ p : ↥(Set.range f)ᶜ, W p (insertBaby q f)) := by
  classical
  let e := Equiv.ofBijective (decode (S := S) (X := X)) decode_bijective
  rw [← e.sum_comp (fun t => ∑ p, W p t), Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro f _
  change (∑ p, W p (insertBaby q f)) = _
  rw [← (parentCases f).sum_comp (fun p => W p (insertBaby q f)), Fintype.sum_sum_type]
  rfl

/-- Death of a cell preserves exactly the tuples which avoid it. -/
def survivorEquiv (p : X) : (S ↪ {x : X // x ≠ p}) ≃ {f : S ↪ X // p ∉ Set.range f} where
  toFun f := ⟨f.trans (Function.Embedding.subtype _), by rintro ⟨s,he⟩; exact (f s).property he⟩
  invFun t := ⟨fun s => ⟨t.val s, fun h => t.property ⟨s,h⟩⟩,
    fun _ _ he => t.val.injective (congrArg Subtype.val he)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by rfl

theorem death_count [Fintype S] [Fintype X] [DecidableEq X] [DecidableEq S]
    (p : X) (W : (S ↪ X) → ℝ) :
    (∑ f : S ↪ {x : X // x ≠ p}, W (f.trans (Function.Embedding.subtype _))) =
      ∑ f : {t : S ↪ X // p ∉ Set.range t}, W f := (survivorEquiv p).sum_comp (fun f => W f.val)

end
end Research.SampleProjection
