import MettapediaFourColor.StraightPoleShortGain

/-!
# Two adjacent middles of a shortest four-step walk
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- The two middle vertices share both intermediate vertices.
One of the middle vertices touches the common large centre. -/
def MiddleEdge (G : SimpleGraph W) [G.LocallyFinite] (v a b : W) :=
  ∃ p q u t, G.Adj v p ∧ G.Adj p q ∧ G.degree p ≤ 6 ∧ G.degree q ≤ 6 ∧
    G.Adj a u ∧ G.Adj u p ∧ G.Adj u q ∧ G.Adj b t ∧ G.Adj t p ∧ G.Adj t q

def ClearMiddle (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∀ a b, PartnerOf G v a → PartnerOf G v b → MiddleEdge G v a b → a = b

def OpenRims (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ v, 7 ≤ G.degree v → ApartAt G v ∧ ClearMiddle G v

theorem Separated.openRims (h : Separated G 4) : OpenRims G := by
  intro v d
  refine ⟨h.free v d,?_⟩
  rintro a b s t ⟨_,_,_,_,_,_,_,_,ax,xp,_,by',yp,_⟩
  exact h v d a b s t ⟨.cons ax (.cons xp (.cons yp.symm (.cons by'.symm .nil))),by simp⟩

theorem OpenRims.obstruction (no : ¬OpenRims G) (free : NoTriangle G) :
    ∃ v a b, 7 ≤ G.degree v ∧ PartnerOf G v a ∧ PartnerOf G v b ∧ a ≠ b ∧
      MiddleEdge G v a b ∧ (∃ t : G.Walk a b, t.length = 4) ∧
        ∀ t : G.Walk a b, 4 ≤ t.length := by
  by_contra h
  apply no
  intro v d
  refine ⟨free v d,?_⟩
  intro a b s t m
  by_contra ne
  apply h
  refine ⟨v,a,b,d,s,t,ne,m,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,ax,xp,_,by',yp,_⟩ := m
    exact ⟨.cons ax (.cons xp (.cons yp.symm (.cons by'.symm .nil))),by simp⟩
  intro l
  exact le_of_not_gt fun lt => ne (free v d a b s t ⟨l,by omega⟩)

end
end FourColor.Augment.Local.Straight.Surround
