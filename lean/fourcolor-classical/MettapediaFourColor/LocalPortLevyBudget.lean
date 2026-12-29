import MettapediaFourColor.LocalPortLevyNear

/-! # A uniform expenditure bound for arbitrary outside degrees -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W] [DecidableEq W]

/-- Outside vertices completely surrounded by marks. Each is a separate
component of the complement and can be filled independently. -/
def holes (G : SimpleGraph W) (s : Finset W) :=
  sᶜ.filter fun h => (spokesIn G sᶜ h).card = 0

include geo
theorem enough_gaps (touch : (spokesIn G s h).Nonempty) (avoid : ¬Ray.Row R s)
    (lo : 6 ≤ G.degree h) (hi : G.degree h ≤ 11) :
    6 ≤ (spokesIn G sᶜ h).card + 2 * (starts R s h).card := by
  by_contra! no
  have pos : 0 < weight G sᶜ h := by rw [measure geo,← same_runs geo]; omega
  have : NeZero (G.degree h) := ⟨by omega⟩
  obtain ⟨r,o,m⟩ := first_run geo rfl touch pos
  have := positive_boundary geo touch pos
  have := valence (G := G) s h
  exact avoid ⟨_,_,rfl,lo,hi,inferInstance,_,o,fun i t => m i (by omega)⟩

theorem not_one (skip : ¬Broken R s) (lo : 12 ≤ G.degree h) (hi : G.degree h ≤ 13) :
    (spokesIn G sᶜ h).card ≠ 1 := by
  intro one
  obtain ⟨x,m⟩ := Finset.card_pos.mp (by omega : 0 < (spokesIn G sᶜ h).card)
  let nz := show NeZero (G.degree h) from ⟨by omega⟩
  obtain ⟨r,o,rfl⟩ := RimAt.around geo rfl (mem_spokesIn.mp m).2
  refine skip ⟨_,_,nz,rfl,_,o,.inr ⟨by omega,?_⟩⟩
  intro i n
  by_contra t
  exact n (o.dist (Finset.card_le_one.mp one.le _ (mem_spokesIn.mpr
    ⟨Finset.mem_compl.mpr t,o.spoke i⟩) _ m))

theorem budget (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (clear : Ray.Clear R s) (clean : Curvature.Seam.Clear R s)
    (avoid : ¬Ray.Row R s) (skip : ¬Broken R s) (out : h ∉ s) :
    cost G s h ≤ 6 * (G.degree h - 6) + if h ∈ holes G s then 12 else 0 := by
  have price := cap (G := G) (s := s) (h := h)
  rw [by_runs geo] at price
  by_cases touch : (spokesIn G s h).Nonempty
  swap
  · have := Finset.not_nonempty_iff_eq_empty.mp touch
    rw [this,Finset.card_empty] at price
    omega
  obtain ⟨p,m⟩ := touch
  obtain ⟨u,adj⟩ := mem_spokesIn.mp m
  have lo := closed u adj.symm out
  by_cases six_h : G.degree h = 6
  · obtain ⟨r,o,_⟩ := RimAt.around geo six_h adj
    rw [six geo six_h avoid o]
    omega
  by_cases seven_h : G.degree h = 7
  · obtain ⟨r,o,_⟩ := RimAt.around geo seven_h adj
    have := seven geo sub clear clean out seven_h avoid o
    omega
  have val := valence (G := G) s h
  have run : (starts R s h).card ≤ (spokesIn G sᶜ h).card := by
    rw [same_runs geo]
    exact Finset.card_le_card fun _ a => mem_spokesIn.mpr
      ⟨(mem_starts.mp a).1,(mem_starts.mp a).2.choose_spec.1.1⟩
  by_cases short : G.degree h ≤ 11
  · have min := enough_gaps geo ⟨p,m⟩ avoid lo short
    by_cases small : G.degree h ≤ 9 ∧ (spokesIn G sᶜ h).card = 2
    · let nz : NeZero (G.degree h) := ⟨by omega⟩
      have e := near geo sub clean avoid skip rfl small.2 (by omega) small.1
      omega
    omega
  by_cases full : (spokesIn G sᶜ h).card = 0
  · rw [ite_eq_left (show h ∈ holes G s from Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr out,full⟩)]
    omega
  have some_mark := positive_runs geo ⟨p,m⟩ (Finset.card_pos.mp (Nat.pos_of_ne_zero full))
  have := not_one geo (h := h) skip
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
