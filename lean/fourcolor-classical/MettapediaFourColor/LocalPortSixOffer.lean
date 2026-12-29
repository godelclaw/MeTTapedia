import MettapediaFourColor.LocalPortFourSites
import MettapediaFourColor.LocalPortSixClosed

/-!
# Freeing a colour except at one of two prescribed exits

With another vacancy at the rim we ignore that position and one
chosen exit. With every rim vertex present, use the exact opening
ratios in the orbit of the given field.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] {l : Fin 6 → W} {v : W}

theorem six_disk (d : Triple.Atlas R) (rim : RimAt R x l) (m : x ∈ t) :
    Divides (erase G (· ∈ t)) l := by
  intro w a i turn
  obtain ⟨j,n,u,g,v,k⟩ := d.six rim w a i turn
  refine ⟨j,n,u,g,?_,k⟩
  intro r s e same
  exact v ⟨fun h => e.1 (h.symm ▸ m),fun h => e.2.1 (h.symm ▸ m),e.2.2⟩ same

variable [Finite W]

theorem except_two (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v) (m : x ∈ t) (p : W → Ink) :
    ∃ r, (p = r ∨ Vertex.Step (erase G (· ∈ t)) p r) ∧
      ∃ c, ∀ ⦃j⦄, G.Adj x j → r j = c → j = y ∨ j = v := by
  obtain ⟨z,f,start⟩ := RimAt.around d.geo six e
  obtain ⟨i,rfl⟩ := f.covers a
  obtain ⟨r,g,c,hit⟩ := release_six (six_disk d f m) i
    (by rintro rfl; exact ne start.symm) p
  refine ⟨r,g,c,?_⟩
  intro j edge same
  obtain ⟨k,rfl⟩ := f.covers edge
  rcases hit k same with rfl|rfl
  · exact .inl start
  exact .inr rfl

theorem short_offer (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v)
    (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (easy : G.Adj y v ∨ y ∈ t ∨ v ∈ t) :
    ∃ r, (p = r ∨ Vertex.Step (erase G (· ∈ t)) p r) ∧
      ∃ c u, (u = y ∨ u = v) ∧ ∀ ⦃j⦄, j ∉ t → G.Adj x j → r j = c → j = u := by
  obtain ⟨r,path,c,hit⟩ := except_two d six e a ne m p
  have good : Vertex.Proper (erase G (· ∈ t)) r := by
    rcases path with rfl|step
    · exact ok
    exact Vertex.route_proper ok (.single step)
  refine ⟨r,path,c,?_⟩
  by_cases k : v ∉ t ∧ r v = c
  · refine ⟨v,.inr rfl,?_⟩
    intro j o jx eq
    refine (hit jx eq).resolve_left ?_
    rintro rfl
    have adj := easy.resolve_right (not_or.mpr ⟨o,k.1⟩)
    exact good ⟨o,k.1,adj⟩ (eq.trans k.2.symm)
  refine ⟨y,.inl rfl,?_⟩
  intro j o jx eq
  exact (hit jx eq).resolve_right (by rintro rfl; exact k ⟨o,eq⟩)

theorem beside_hole (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v)
    (m : x ∈ t) (p : W → Ink) (hole : v ∈ t) :
    ∃ r, Vertex.Route (erase G (· ∈ t)) p r ∧
      ∃ c, ∀ ⦃j⦄, j ∉ t → G.Adj x j → r j = c → j = y := by
  obtain ⟨r,path,c,hit⟩ := except_two d six e a ne m p
  refine ⟨r,path.elim (fun h => h ▸ Relation.ReflTransGen.refl) (.single ·),c,?_⟩
  intro j o jx eq
  exact (hit jx eq).resolve_right (fun h => o (h.symm ▸ hole))

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
