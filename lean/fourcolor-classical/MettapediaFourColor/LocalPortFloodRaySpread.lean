import MettapediaFourColor.LocalPortFloodPrivateRays

/-!
# A straight two-step path puts a shared site on each flank
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  {v s x p y : W}

theorem Ray.wing (a : Ray H v s x) (geo : WheelGeometricDomain.Data R)
    (len : H.degree s = 6) (e : H.Adj x y) (f : H.Adj s y) : SharedSite H v y := by
  let d : H.Dart := ⟨(s,x),a.stem.symm⟩
  let z (i : Index 1) := petal R d i
  have adj (i j) : H.Adj (z i) (z j) ↔ Near i j :=
    (petal_edge_iff R d geo.cyclic (n := 1) len geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)
  obtain ⟨i,iv⟩ : ∃ i, z i = v := WheelNeighborhood.covers R d geo.cyclic (n := 6) len a.edge
  obtain ⟨j,jy⟩ : ∃ j, z j = y := WheelNeighborhood.covers R d geo.cyclic (n := 6) len f
  have off : i ≠ 0 := fun h => a.far (.inl (iv.symm.trans (congrArg z h)))
  have miss : ¬Near 0 i := fun t => a.far (.inr (iv ▸ (adj 0 i).mpr t))
  have none (t) (l : Near 0 t) (r : Near i t) : False :=
    (petal_adjacent R d t).ne (a.one _ ((adj 0 t).mpr l) (by rw [← iv];exact (adj i t).mpr r)).symm
  have test : ∀ i j : Index 1, i ≠ 0 → ¬Near 0 i → Near 0 j →
      (∀ t, Near 0 t → Near i t → False) → ∃ k, Near j k ∧ Near k i := by
    unfold Near
    decide +kernel
  obtain ⟨k,b,c⟩ := test i j off miss ((adj 0 j).mp (by rwa [jy])) none
  refine ⟨?_,s,z k,(petal_adjacent R d k).ne,f.symm,?_,a.edge,?_⟩
  · rintro (eq|l)
    · exact a.far (.inr (eq.symm ▸ e))
    exact f.ne (a.one _ e l.symm).symm
  · rw [← jy]
    exact (adj j k).mpr b
  rw [← iv]
  exact (adj k i).mpr c

theorem Ray.next (a : Ray H v s x) (geo : WheelGeometricDomain.Data R) (b : Belt H v)
    (far : ¬CloseTwo H v p) (five : H.degree p = 5) (pet : H.Adj p x) :
    Ray H s x p := by
  refine ⟨a.stem,pet,?_,?_⟩
  · rintro (eq|f)
    · exact far (.inl (.inr (eq ▸ a.edge)))
    exact far (.inr ⟨s,f,a.edge⟩)
  intro t h e
  by_contra d
  have tx := (square geo h e.symm a.stem.symm pet.symm
    (fun m => far (.inl (.inr (m.symm ▸ a.edge)))) d).resolve_left
    (fun w => far (.inr ⟨_,w,a.edge⟩))
  have wing := a.wing geo (b.first _ a.edge.symm) tx.symm e
  have := b.beyond _ wing p h.symm
  omega

theorem Ray.spread (a : Ray H v s x) (geo : WheelGeometricDomain.Data R) (b : Belt H v)
    (far : ¬CloseTwo H v p) (five : H.degree p = 5) (pet : H.Adj p x)
    (adj : H.Adj p y) (near : H.Adj x y) : H.degree y = 6 := by
  have len := b.single _ _ a.stem a.edge a.far a.one
  obtain ⟨away,u,w,d,e,f,g,h⟩ := (a.next geo b far five pet).wing geo len adj near
  suffices ∃ t, H.Adj x t ∧ H.Adj s t ∧ H.Adj y t by
    obtain ⟨t,m,n,q⟩ := this
    exact b.beyond _ (a.wing geo (b.first _ a.edge.symm) m n) y q.symm
  by_cases eq : u = x
  · subst u
    have link := (square geo near f h g.symm d
      (fun r => away (.inl r.symm))).resolve_right
      (fun r => away (.inr r))
    exact ⟨w,link,h.symm,f⟩
  have link := (square geo near e g a.stem.symm (Ne.symm eq)
    (fun r => away (.inl r.symm))).resolve_right (fun r => away (.inr r))
  exact ⟨u,link,g.symm,e⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
