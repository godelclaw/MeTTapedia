import MettapediaFourColor.StraightPoleCorner

/-!
# Two separated points of the frontier force four different sevens
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

variable [Fintype W] {U : Finset W} {a b c d i j : W}


theorem fringe_clique (surf : Surface G) (hard : Stalled G ∅ U)
    (low : ∀ a, G.degree a ≤ 7) (few : (LargeFaces G).card ≤ 3)
    (h : Fringe G U i) (g : Fringe G U j) (ne : i ≠ j) : G.Adj i j := by
  classical
  by_contra miss
  obtain ⟨a,p,_⟩ := other_corner surf hard low h (.inr rfl)
  obtain ⟨b,q,ba⟩ := other_corner surf hard low h (.inl p.1)
  obtain ⟨c,r,_⟩ := other_corner surf hard low g (.inr rfl)
  obtain ⟨d,s,dc⟩ := other_corner surf hard low g (.inl r.1)
  have diff {x y} (l : CornerAt G U i x) (t : CornerAt G U j y) : x ≠ y := by
    rintro rfl
    exact (l.only h.1 hard (low _) t.2.1.symm g.1).elim ne miss
  have large {x z} (l : CornerAt G U x z) (n : x ∉ bank G U) : z ∈ LargeFaces G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,((l.block n).bank_large hard).1⟩
  let T : Finset W := {a,b,c,d}
  have sub : T ⊆ LargeFaces G := by
    intro x m
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact large p h.1
    · exact large q h.1
    · exact large r g.1
    exact large s g.1
  have l := Finset.card_le_card sub
  have t : T.card = 4 := by
    simp [T,ba.symm,dc.symm,diff p r,diff p s,diff q r,diff q s]
  omega

omit [Fintype W] [G.LocallyFinite] in
theorem skip_all (row : Around G) (side : Flood.Sides G) (it : G.Adj i a)
    (T : Finset W) (all : ∀ x ∈ T, x ≠ a → G.Adj a x) :
    Passage G i (insert a (T : Set W)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using row.first i a
  | @insert b S out ih =>
    have p := ih (fun x m => all x (Finset.mem_insert_of_mem m))
    by_cases h : b = a
    · subst b
      simpa using p
    have q := p.add side it (all b (Finset.mem_insert_self _ _) h) (.inl rfl)
    rw [Finset.coe_insert,Set.insert_comm]
    exact q

end
end FourColor.Augment.Local.Straight.Surround
