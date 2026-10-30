import MettapediaFourColor.CliqueSeparatorColouring

/-!
# Intrinsic recognition and terminating clique decomposition

Atoms are maximal induced pieces with no proper clique separation of
adhesion at most three. They are defined directly from graph adjacency.
No decomposition tree, successful move history or colouring is part of
their definition. Finiteness supplies maximal atoms and a strict split
whenever a current piece is not atomic.
-/

namespace FourColor.IntrinsicCliqueAtoms

open CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def IsAtom (s : Finset V) : Prop := ¬ ∃ left right, Split G s left right

def IsMaximalAtom (ambient s : Finset V) : Prop :=
  s ⊆ ambient ∧ IsAtom G s ∧
    ∀ t, s ⊆ t → t ⊆ ambient → IsAtom G t → t = s

/-- Intrinsic finite maximization, independent of any colouring. -/
theorem exists_maximal {ambient s : Finset V} (inside : s ⊆ ambient)
    (atomic : IsAtom G s) :
    ∃ t, s ⊆ t ∧ IsMaximalAtom G ambient t := by
  let candidates := ambient.powerset.filter fun t => s ⊆ t ∧ IsAtom G t
  have start : s ∈ candidates := by simp [candidates,inside,atomic]
  obtain ⟨t,member,maximal⟩ := Finset.exists_max_image candidates Finset.card ⟨s,start⟩
  have data : t ⊆ ambient ∧ s ⊆ t ∧ IsAtom G t := by
    simpa [candidates] using member
  refine ⟨t,data.2.1,data.1,data.2.2,?_⟩
  intro u larger bound atom
  have candidate : u ∈ candidates := by
    simp [candidates,bound,Finset.Subset.trans data.2.1 larger,atom]
  exact (Finset.eq_of_subset_of_card_le larger (maximal u candidate)).symm

/-- An atom cannot straddle a clique separator: restricting both shores
would itself split the atom. -/
theorem lies_in_one_shore {ambient left right s : Finset V}
    (split : Split G ambient left right) (inside : s ⊆ ambient)
    (atomic : IsAtom G s) : s ⊆ left ∨ s ⊆ right := by
  by_contra neither
  have notLeft : ¬ s ⊆ left := by tauto
  have notRight : ¬ s ⊆ right := by tauto
  obtain ⟨x,xs,xl⟩ := Finset.not_subset.mp notLeft
  obtain ⟨y,ys,yr⟩ := Finset.not_subset.mp notRight
  apply atomic
  refine ⟨s ∩ left,s ∩ right,?_⟩
  have shared : (s ∩ left) ∩ (s ∩ right) ⊆ left ∩ right := by
    intro v member
    simp only [Finset.mem_inter] at member ⊢
    exact ⟨member.1.2,member.2.2⟩
  refine ⟨Finset.inter_subset_left,Finset.inter_subset_left,?_,?_,?_,?_,?_,?_⟩
  · ext v
    have bound := @inside v
    have covered : v ∈ ambient ↔ v ∈ left ∨ v ∈ right := by
      rw [← split.cover,Finset.mem_union]
    simp only [Finset.mem_union,Finset.mem_inter]
    tauto
  · apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun eq =>
      xl (Finset.mem_inter.mp (eq.symm ▸ xs)).2⟩
  · apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun eq =>
      yr (Finset.mem_inter.mp (eq.symm ▸ ys)).2⟩
  · intro u hu v hv different
    exact split.clique (shared hu) (shared hv) different
  · exact (Finset.card_le_card shared).trans split.small
  · intro u v ul ur vr vl
    have hu := Finset.mem_inter.mp ul
    have hv := Finset.mem_inter.mp vr
    exact split.edges hu.2 (fun h => ur (Finset.mem_inter.mpr ⟨hu.1,h⟩))
      hv.2 (fun h => vl (Finset.mem_inter.mpr ⟨hv.1,h⟩))

/-- The geometric base predicate is tested on intrinsic maximal atoms. -/
def Recognized (base : Finset V → Prop) (ambient : Finset V) : Prop :=
  ∀ s, IsMaximalAtom G ambient s → base s

/-- A selected split preserves recognition. An atom belonging only to the
opposite shore lies wholly in the small clique and is a small base itself. -/
theorem recognized_shores (base : Finset V → Prop)
    (small_base : ∀ s, s.card ≤ 3 → base s)
    {ambient left right : Finset V} (split : Split G ambient left right)
    (recognized : Recognized G base ambient) :
    Recognized G base left ∧ Recognized G base right := by
  have side (side other : Finset V) (side_subset : side ⊆ ambient)
      (shared_small : (side ∩ other).card ≤ 3)
      (covered : ∀ t, IsAtom G t → t ⊆ ambient → t ⊆ side ∨ t ⊆ other) :
      Recognized G base side := by
    intro s atom
    obtain ⟨t,st,maximum⟩ := exists_maximal G
      (Finset.Subset.trans atom.1 side_subset) atom.2.1
    rcases covered t maximum.2.1 maximum.1 with same | opposite
    · have eq := atom.2.2 t st same maximum.2.1
      exact eq ▸ recognized t maximum
    · apply small_base
      apply le_trans (Finset.card_le_card (t := side ∩ other) ?_) shared_small
      intro v hv
      exact Finset.mem_inter.mpr ⟨atom.1 hv,opposite (st hv)⟩
  constructor
  · exact side left right split.left_subset split.small
      (fun t atom inside => lies_in_one_shore G split inside atom)
  · exact side right left split.right_subset (by simpa [Finset.inter_comm] using split.small)
      (fun t atom inside => (lies_in_one_shore G split inside atom).symm)

/-- Conversely, intrinsic recognition composes along an actual separator.
Every maximal atom of the union is a maximal atom of one of the shores. -/
theorem recognized_union (base : Finset V → Prop)
    {ambient left right : Finset V} (split : Split G ambient left right)
    (leftRecognized : Recognized G base left)
    (rightRecognized : Recognized G base right) : Recognized G base ambient := by
  intro s atom
  rcases lies_in_one_shore G split atom.1 atom.2.1 with sl | sr
  · apply leftRecognized s
    refine ⟨sl,atom.2.1,?_⟩
    intro t st tl atomic
    exact atom.2.2 t st (Finset.Subset.trans tl split.left_subset) atomic
  · apply rightRecognized s
    refine ⟨sr,atom.2.1,?_⟩
    intro t st tr atomic
    exact atom.2.2 t st (Finset.Subset.trans tr split.right_subset) atomic

theorem recognized_atomic (base : Finset V → Prop) {s : Finset V}
    (atomic : IsAtom G s) (good : base s) : Recognized G base s := by
  intro t atom
  have eq := atom.2.2 s atom.1 Finset.Subset.rfl atomic
  exact eq ▸ good

/-- Colouring follows from the intrinsic atom condition by strict cardinal
descent. The proof selects separators; the caller supplies no history. -/
theorem colorable_of_atoms {n : ℕ} {ambient : Finset V}
    (bases : ∀ s, IsMaximalAtom G ambient s → (G.induce (s : Set V)).Colorable n) :
    (G.induce (ambient : Set V)).Colorable n := by
  have descend : ∀ s : Finset V, s ⊆ ambient →
      (G.induce (s : Set V)).Colorable n := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro inside
      by_cases atomic : IsAtom G s
      · obtain ⟨t,st,maximum⟩ := exists_maximal G inside atomic
        exact ⟨restrict G st (bases t maximum).some⟩
      · obtain ⟨left,right,split⟩ := not_not.mp atomic
        have leftSmaller : left ⊂ s :=
          Finset.ssubset_iff_subset_ne.mpr ⟨split.left_subset,fun eq => by
            have := split.left_strict
            rw [eq] at this
            omega⟩
        have rightSmaller : right ⊂ s :=
          Finset.ssubset_iff_subset_ne.mpr ⟨split.right_subset,fun eq => by
            have := split.right_strict
            rw [eq] at this
            omega⟩
        exact CliqueSeparatorColouring.colorable G split
          (ih left leftSmaller (Finset.Subset.trans split.left_subset inside))
          (ih right rightSmaller (Finset.Subset.trans split.right_subset inside))
  exact descend ambient Finset.Subset.rfl

end
end FourColor.IntrinsicCliqueAtoms
