import MettapediaFourColor.HexLayerCommon
import MettapediaFourColor.ShoreMerge

/-!
# Witness reconstruction through the two six-cycles and the seven-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

/-- The order on any induced separating cycle is the planar order
for the disk retained on the other side. -/
def Disks (H : SimpleGraph W) :=
  ∀ {k : ℕ} [NeZero k] {C D : Set W} {Z : Fin k → W},
    Fence H C D Z → C.Nonempty → D.Nonempty → PlanarCuts (erase H (· ∈ C)) Z

theorem colour [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (small : Supply H) (conn : H.Connected) (disk : Disks H)
    (s : Fence H A B z) (m : 3 ≤ A.ncard) (n : 3 ≤ B.ncard)
    (left : ∀ i, Wide H A z i) (right : ∀ i, Wide H B z i)
    (t : Three H A z) : ∃ c, Vertex.Proper H c := by
  have a : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have b : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have r := s.full conn geo.cyclic geo.triangular a b
  obtain ⟨y,h⟩ := find geo s r left conn m
  have d := h.fence geo r (left 1) t
  have u : (base B z).Nonempty := ⟨z 0,.inr ⟨0,by decide,rfl⟩⟩
  have l := regular s (disk s.symm b a) (supplies geo s small conn a n right)
  have k := regular s.symm (disk s a b) (supplies geo s.symm small conn b m left)
  have g := h.expanded r t small conn (disk d u h.remainder)
  obtain ⟨_,_,p,q⟩ := common l k g
  exact s.glue p q

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
