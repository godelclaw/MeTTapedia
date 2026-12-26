import MettapediaFourColor.LocalPortJunctionAllocation

/-!
# Terminating arms

A set containing one attachment, closed along the unmarked
edges and touching no other attachment, prevents all returns
through that arm. Its test is geometric and needs no colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

def Stops (H : SimpleGraph U) (S : U → Prop) (x y : U) :=
  ∃ P : U → Prop, P y ∧
    (∀ ⦃i j⦄, P i → (rest H S).Adj i j → P j) ∧
    ∀ ⦃w z⦄, P z → Contact H S w z → w = x ∧ z = y

theorem stops (s : Stops H S x y) (f : Contact H S w z) (p : (rest H S).Reachable y z) :
    w = x ∧ z = y := by
  obtain ⟨P,h,close,only⟩ := s
  obtain ⟨q⟩ := p
  apply only _ f
  clear f only
  induction q with
  | nil => exact h
  | cons e _ ih => exact ih (close h e)

theorem dead_end (e : Contact H S x y) (leaf : ∀ i, H.Adj y i → i = x) : Stops H S x y := by
  refine ⟨(· = y),rfl,?_,?_⟩
  · rintro _ j rfl d
    exact (d.2.2 ((leaf _ d.1).symm ▸ e.1)).elim
  rintro w _ rfl f
  exact ⟨leaf _ f.2.2.symm,rfl⟩

theorem short_arm (e : Contact H S x y) (l : (rest H S).Adj y z)
    (pair : ∀ i, H.Adj y i → i = x ∨ i = z) (leaf : ∀ i, H.Adj z i → i = y) :
    Stops H S x y := by
  refine ⟨fun i => i = y ∨ i = z,.inl rfl,?_,?_⟩
  · rintro _ j (rfl|rfl) d
    · exact .inr ((pair _ d.1).resolve_left (fun eq => d.2.2 (eq.symm ▸ e.1)))
    exact .inl (leaf _ d.1)
  rintro w _ (rfl|rfl) f
  · exact ⟨(pair _ f.2.2.symm).resolve_right (fun eq => l.2.2 (eq ▸ f.1)),rfl⟩
  exact (e.2.1 ((leaf _ f.2.2.symm) ▸ f.1)).elim

def Pruned (H : SimpleGraph U) (S : U → Prop) :=
  (∀ ⦃i j⦄, H.Adj i j → S i → ¬ S j) ∧
    ∀ ⦃i j k⦄, Contact H S i j → Contact H S i k →
      ¬ Stops H S i j → ¬ Stops H S i k → j = k

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
