import MettapediaFourColor.LocalPortLevyTest

/-! # A surviving nontrivial component must leave ten pentagons outside -/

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


/-- An outside pentagon cannot be an isolated hole of a closed set. -/
theorem open_end (closed : Ray.Closed G s) (x : W) (m : x ∈ Fives G \ s) :
    x ∉ s ∪ holes G s := by
  obtain ⟨a,n⟩ := Finset.mem_sdiff.mp m
  have five : G.degree x = 5 := (Finset.mem_filter.mp a).2
  obtain ⟨p,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp (by omega)
  intro w
  have z := (hole_iff.mp ((Finset.mem_union.mp w).resolve_left n)).2 p e
  have := closed z e.symm n
  omega

include geo
theorem ten (c : G.Preconnected) (e : Euler G) (k : Together G s)
    (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (large : 3 < s.card) (few : (Fives G \ s).card < 10) :
    balance G s < 36 := by
  by_cases low : (Fives G \ s).card < 8
  · exact connected geo c e k sub low
  obtain ⟨x,m⟩ := Finset.card_pos.mp (by omega : 0 < (Fives G \ s).card)
  have out := open_end closed x m
  obtain ⟨a,b⟩ := fill geo k (Finset.Subset.refl (holes G s))
  have n : (s ∪ holes G s).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < s.card)).mono Finset.subset_union_left
  have short := a.six geo c n (fun eq => out (eq.symm ▸ Finset.mem_univ _))
  rw [balance,no_detached k large,Finset.card_empty]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
