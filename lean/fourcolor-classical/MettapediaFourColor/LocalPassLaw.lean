import MettapediaFourColor.LocalStarPass

/-!
# A connectivity test using only two types of changes

The star moves have bounded radius. In the remaining test the input
field is stable, one matched site changes sign, then arbitrary downhill
turns restore stability. Any way to perform just those transitions
together with star moves and singleton edits suffices for connectivity.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t : V → F2} {x y b z : V} {n : ℕ} {a : Labels G n}

/-- Sufficient local tests on a proposed move set. -/
structure Tests (G : SimpleGraph V) (ok : Region V) : Prop where
  unit : ∀ i j, G.Adj i j → ok {s(i,j)}
  small : ∀ E, Width 6 E → Radius G 2 E → ok E
  release : ∀ (u v : Field G) i j, (req G u.val).Adj i j →
    Cool G (turn u.val i) v.val → Walk ok (root u) (root v)

variable {ok : Region V}

def Joins (ok : Region V) (G : SimpleGraph V) (s t : V → F2) :=
  ∃ u v : Field G, Cool G s u.val ∧ Cool G t v.val ∧ Walk ok (root u) (root v)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Joins.rev (h : Joins ok G t s) : Joins ok G s t := by
  obtain ⟨u,v,k,l,r⟩ := h
  exact ⟨v,u,l,k,Walk.rev r⟩

theorem Pass.easy (g : Geometry G) (h : Pass a s t x y) (test : Tests G ok)
    (l : Good G s) : Joins ok G s t := by
  obtain ⟨v,r⟩ := settle g t
  obtain ⟨i,e⟩ := h.swap.covered g
  refine ⟨⟨s,l⟩,v,.refl,r,test.release _ _ x i e ?_⟩
  change Cool G (turn s x) _
  rw [h.mid]
  exact .head ⟨y,h.rev.up g,by rw [twice]⟩ r

theorem Pass.hard (g : Geometry G) (h : Pass a s t x y) (test : Tests G ok)
    (d : Hot G s b) (r : Hot G t z) (u : G.Adj x b) : Joins ok G s t := by
  obtain ⟨E,⟨j,l⟩,e⟩ := h.star g d r u
  exact ⟨⟨_,h.resolved g d r u⟩,⟨_,h.rev.swap.resolved g r d (h.same_hub g d u r)⟩,
    .single ⟨b,d,rfl⟩,.single ⟨z,r,rfl⟩,.single ⟨E,test.small E j l,e⟩⟩

theorem Pass.join (g : Geometry G) (h : Pass a s t x y) (test : Tests G ok) :
    Joins ok G s t := by
  by_cases l : Good G s
  · exact h.easy g test l
  by_cases r : Good G t
  · exact (h.rev.easy g test r).rev
  obtain ⟨b,d⟩ := not_forall_not.mp (mt stable.mpr l)
  obtain ⟨z,m⟩ := not_forall_not.mp (mt stable.mpr r)
  rcases h.attach g d with e|e
  · exact h.hard g test d m e
  exact h.swap.hard g test d m e

theorem twin_tests (g : Geometry G) : Tests G (Twin G) where
  unit := twin_unit
  small E l r := by
    obtain ⟨c,m⟩ := r
    exact ⟨l,{c},by simp,fun x y h => ⟨c,Finset.mem_singleton_self _,m x y h⟩⟩
  release u v _ _ e t := realize twin_unit (.single (twin_release g u.property v e t))

end
end FourColor.Augment.Local
