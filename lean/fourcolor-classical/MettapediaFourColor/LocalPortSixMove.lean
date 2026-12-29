import MettapediaFourColor.LocalPortSixOffer

/-!
# Offering a vacancy to any prescribed pair at a six

The orbit used to find the exit keeps all previous restorations.
Only the final insertion may open a new hole.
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

variable [G.LocallyFinite] [Finite W] [DecidableEq W] {v : W}

theorem six_offer (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v)
    (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ r, Vertex.Route (erase G (· ∈ t)) p r ∧
      ∃ c u, (u = y ∨ u = v) ∧ ∀ ⦃j⦄, j ∉ t → G.Adj x j → r j = c → j = u := by
  by_cases seen : ∃ h ∈ t, G.Adj x h
  · obtain ⟨h,mh,hx⟩ := seen
    by_cases yh : y = h
    · obtain ⟨r,l,c,w⟩ := beside_hole d six a hx (yh ▸ ne.symm) m p mh
      exact ⟨r,l,c,v,.inr rfl,w⟩
    obtain ⟨r,l,c,w⟩ := beside_hole d six e hx yh m p mh
    exact ⟨r,l,c,y,.inl rfl,w⟩
  letI := Fintype.ofFinite W
  obtain ⟨z,f,start⟩ := RimAt.around d.geo six e
  obtain ⟨i,rfl⟩ := f.covers a
  let E := erase G (· ∈ t)
  let S := slice E (Vertex.Route E p)
  have edges (i : Fin 6) : E.Adj (z i) (z (i+1)) :=
    ⟨fun h => seen ⟨_,h,f.spoke i⟩,fun h => seen ⟨_,h,f.spoke _⟩,f.edge d.geo.triangular i⟩
  by_cases full : ∀ q ∈ S, Full (q ∘ z)
  · have live : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,.refl⟩⟩
    obtain ⟨r,mr,j,hj,free⟩ := Hex.two (z := z) (fun u => six_disk d (f.add u) m)
      (Stable.orbit E p).closed edges full live i (by rintro rfl; exact ne start.symm)
    refine ⟨r,(Finset.mem_filter.mp mr).2.2,r (z j),z j,?_,?_⟩
    · rcases hj with rfl|rfl
      · exact .inl start
      exact .inr rfl
    intro w _ ew eq
    obtain ⟨k,rfl⟩ := f.covers ew
    exact congrArg z (free k eq)
  unfold Full at full
  push Not at full
  obtain ⟨r,mr,c,miss⟩ := full
  refine ⟨r,(Finset.mem_filter.mp mr).2.2,c,y,.inl rfl,?_⟩
  intro w _ ew eq
  obtain ⟨k,rfl⟩ := f.covers ew
  exact (miss k eq).elim

theorem six_send (d : Triple.Atlas R) (six : G.degree x = 6)
    (e : G.Adj x y) (a : G.Adj x v) (ne : y ≠ v)
    (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ u, (u = y ∨ u = v) ∧ ∃ r, Vertex.Route (erase G (· ∈ t)) p r ∧
      Vertex.Proper (erase G (· ∈ (insert u t).erase x)) r := by
  obtain ⟨w,l,c,u,hu,only⟩ := six_offer d six e a ne m ok
  refine ⟨u,hu,_,l.trans (isolated m w c),fill_free
    (reopen (Finset.subset_insert u _) (Vertex.route_proper ok l)) c ?_⟩
  intro j out edge eq
  have n : j ∉ t := fun k => out (Finset.mem_insert.mpr (.inr k))
  exact out (Finset.mem_insert.mpr (.inl (only n edge eq)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
