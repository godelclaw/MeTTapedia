import MettapediaFourColor.StraightPoleHalf

/-!
# Four exact cyclic profiles left by the spacing test
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- The extra alternative at eight or nine sites is the reflected orientation. -/
def Hot {n : ℕ} (s : Finset (Index n)) :=
  ∃ i, (n = 2 ∧ s = {i,i+3}) ∨
    (n = 3 ∧ (s = {i,i+1,i+4} ∨ s = {i,i+1,i+5} ∨ s = {i,i+1,i+4,i+5})) ∨
    (n = 4 ∧ (s = {i,i+1,i+4,i+5} ∨ s = {i,i+1,i+5,i+6}))

theorem hot_seven (f : Index 2 → Prop) [DecidablePred f] (skip : SkipTwo f)
    (miss : ∀ i, f i → ¬f (i+1)) (h : 1 < (Finset.univ.filter f).card) :
    Hot (Finset.univ.filter f) := by
  obtain ⟨i,j,a,b,d⟩ := Finset.one_lt_card_iff.mp h
  have move : ∀ i j : Index 2, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
      i + 2 ≠ j → j + 2 ≠ i → i + 3 = j ∨ j + 3 = i := by decide +kernel
  have x := (Finset.mem_filter.mp a).2
  have y := (Finset.mem_filter.mp b).2
  have eq : Finset.univ.filter f = {i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k m
      rcases Finset.mem_insert.mp m with rfl|e
      · exact a
      exact (Finset.mem_singleton.mp e).symm ▸ b
    simpa [d] using seven_bound f skip miss
  rcases move i j d (fun e => miss i x (e.symm ▸ y)) (fun e => miss j y (e.symm ▸ x))
      (fun e => skip i x (e.symm ▸ y)) (fun e => skip j y (e.symm ▸ x)) with l|r
  · exact ⟨i,.inl ⟨rfl,by rw [l,eq]⟩⟩
  exact ⟨j,.inl ⟨rfl,by rw [r,eq,Finset.pair_comm]⟩⟩

theorem hot_eight (f : Index 3 → Prop) [DecidablePred f] (skip : SkipTwo f)
    (h : 2 < (Finset.univ.filter f).card) : Hot (Finset.univ.filter f) := by
  obtain ⟨i,a,b⟩ : ∃ i, f i ∧ f (i+1) := by
    by_contra! no
    have := isolated_bound f skip no
    omega
  have allowed : ∀ i j : Index 3, i + 2 ≠ j → i + 1 + 2 ≠ j → j + 2 ≠ i → j + 2 ≠ i+1 →
      j ∈ ({i,i+1,i+4,i+5} : Finset (Index 3)) := by decide +kernel
  have sub : Finset.univ.filter f ⊆ {i,i+1,i+4,i+5} := by
    intro j m
    have c := (Finset.mem_filter.mp m).2
    exact allowed i j (fun e => skip _ a (e.symm ▸ c)) (fun e => skip _ b (e.symm ▸ c))
      (fun e => skip _ c (e.symm ▸ a)) (fun e => skip _ c (e.symm ▸ b))
  have eq : Finset.univ.filter f = ({i,i+1,i+4,i+5} : Finset _).filter f := by
    refine Finset.Subset.antisymm (fun j m => Finset.mem_filter.mpr
      ⟨sub m,(Finset.mem_filter.mp m).2⟩) (fun j m => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2⟩)
  refine ⟨i,.inr (.inl ⟨rfl,?_⟩)⟩
  have single (x : Index 3) : insert x (∅ : Finset (Index 3)) = {x} := by
    ext y
    simp
  rw [eq] at h ⊢
  by_cases u : f (i+4) <;> by_cases v : f (i+5) <;>
    simp only [Finset.filter_insert,Finset.filter_singleton,a,b,u,v,ite_true,ite_false,
      single,true_or,or_true,eq_self] at h ⊢
  have := Finset.card_insert_le i ({i+1} : Finset (Index 3))
  rw [Finset.card_singleton] at this
  omega

theorem hot_nine (f : Index 4 → Prop) [DecidablePred f] (skip : SkipTwo f)
    (h : 3 < (Finset.univ.filter f).card) : Hot (Finset.univ.filter f) := by
  obtain ⟨i,a,b⟩ : ∃ i, f i ∧ f (i+1) := by
    by_contra! no
    have := isolated_bound f skip no
    omega
  have allowed : ∀ i j : Index 4, i + 2 ≠ j → i + 1 + 2 ≠ j → j + 2 ≠ i → j + 2 ≠ i+1 →
      j ∈ ({i,i+1,i+4,i+5,i+6} : Finset (Index 4)) := by decide +kernel
  have sub : Finset.univ.filter f ⊆ {i,i+1,i+4,i+5,i+6} := by
    intro j m
    have c := (Finset.mem_filter.mp m).2
    exact allowed i j (fun e => skip _ a (e.symm ▸ c)) (fun e => skip _ b (e.symm ▸ c))
      (fun e => skip _ c (e.symm ▸ a)) (fun e => skip _ c (e.symm ▸ b))
  have tight : ∀ i : Index 4, ({i,i+1,i+4,i+5} : Finset (Index 4)).card ≤ 4 ∧
      ({i,i+1,i+5,i+6} : Finset (Index 4)).card ≤ 4 := by decide +kernel
  refine ⟨i,.inr (.inr ⟨rfl,?_⟩)⟩
  by_cases u : f (i+4)
  · left
    apply Finset.eq_of_subset_of_card_le _ ((tight i).1.trans h)
    intro j m
    have ne : j ≠ i+6 := fun e => skip _ u
      (by rw [show i+4+2 = i+6 by abel,← e]; exact (Finset.mem_filter.mp m).2)
    simpa [ne] using sub m
  right
  apply Finset.eq_of_subset_of_card_le _ ((tight i).2.trans h)
  intro j m
  have ne : j ≠ i+4 := fun e => u (e ▸ (Finset.mem_filter.mp m).2)
  simpa [ne] using sub m

end
end FourColor.Augment.Local.Straight.Surround
