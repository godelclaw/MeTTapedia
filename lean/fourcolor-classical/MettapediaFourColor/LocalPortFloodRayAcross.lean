import MettapediaFourColor.LocalPortFloodFlankProfile

/-!
# Opposite positions give private approaches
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
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}


omit [Finite W] in
include geo in
theorem ray_across {z : Index 1 → W} (link : HexLink H x p z) (r : Index 1) :
    Ray H (z r) x (z (r + 3)) := by
  obtain ⟨_,inj,edge,list,adj⟩ := link
  have far : r + 3 ≠ r :=
    (show ∀ i : Index 1, i + 3 ≠ i by decide) r
  have miss : ¬Near (r+3) r :=
    (show ∀ i : Index 1, ¬Near (i+3) i by unfold Near; decide) r
  have sep := mt (adj _ _).mp miss
  refine ⟨edge r,(edge _).symm,?_,?_⟩
  · rintro (eq|e)
    · exact far (inj eq.symm)
    exact sep e
  intro t i j
  by_contra n
  have xt := (square geo i j.symm (edge r).symm (edge _) (fun e => far (inj e)) n).resolve_left sep
  obtain ⟨k,rfl⟩ := list t xt.symm
  have test : ∀ i k : Index 1, Near (i+3) k → Near i k → False := by
    unfold Near
    decide +kernel
  exact test r k ((adj _ _).mp i) ((adj _ _).mp j)

include geo in
theorem across_hex (b : Belt H v) (next : H.Adj v s) :
    ∃ x, Ray H v s x := by
  obtain ⟨z,link⟩ := hex_link geo (b.first _ next) next
  have t := ray_across geo link 0
  rw [link.1] at t
  exact ⟨_,t⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
