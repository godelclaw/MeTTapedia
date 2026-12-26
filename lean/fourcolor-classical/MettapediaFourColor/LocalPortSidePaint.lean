import MettapediaFourColor.LocalPortSideAlternation

/-!
# Two palettes from one partial colouring

The second bit records membership of the given part. The
complement can have paths and cycles of any length. Its alternating
edge labels supply a vertex bit without changing the given part.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {x y z w : U} {b : U → F2}

def rest (H : SimpleGraph U) (A : U → Prop) : SimpleGraph U where
  Adj x y := H.Adj x y ∧ ¬ A x ∧ ¬ A y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem two {t : U → U → F2} (alt : Alternating H t) :
    ∃ c : U → F2, ∀ ⦃i j⦄, H.Adj i j → c i ≠ c j := by
  let d : U → F2 := fun _ => 0
  have v : Viable H d := by
    by_contra no
    obtain ⟨_,p,h⟩ := odd_walk no
    have swap : Alternating (graph H d) t :=
      ⟨fun _ _ e => alt.swap e.1,fun _ _ _ a b => alt.turn a.1 b.1⟩
    rw [even swap p] at h
    contradiction
  obtain ⟨c,ok⟩ := viable_iff.mp v
  exact ⟨c,fun _ _ e => ok ⟨e,rfl⟩⟩

def paint (A : U → Prop) (a c : U → F2) (x : U) : Ink :=
  if A x then (a x,1) else (c x,0)

def OnPart (H : SimpleGraph U) (A : U → Prop) (a : U → F2) :=
  ∀ ⦃x y⦄, H.Adj x y → A x → A y → a x ≠ a y

theorem join {A : U → Prop} {a : U → F2} {t : U → U → F2}
    (given : OnPart H A a) (alt : Alternating (rest H A) t) :
    ∃ c, Vertex.Proper H (paint A a c) := by
  obtain ⟨c,ok⟩ := two alt
  refine ⟨c,fun x y e eq => ?_⟩
  unfold paint at eq
  split_ifs at eq with r s s
  · exact given e r s (congrArg Prod.fst eq)
  · exact one_ne_zero (show (1 : F2) = 0 from congrArg Prod.snd eq)
  · exact zero_ne_one (show (0 : F2) = 1 from congrArg Prod.snd eq)
  exact ok ⟨e,r,s⟩ (congrArg Prod.fst eq)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
