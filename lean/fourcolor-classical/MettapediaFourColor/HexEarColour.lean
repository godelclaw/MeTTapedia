import MettapediaFourColor.HexEarSupply

/-!
# Colouring both sides of a sliding hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W}

variable [Finite W]

theorem Seam.expected (e : Seam H A B z z') (deep : Deep H B z')
    (small : Supply H) (conn : H.Connected)
    (disk : PlanarCuts (erase H (· ∉ kept B z')) z) :
    Expected (offers (erase H (· ∉ kept B z')) z) := by
  obtain ⟨L,R,p⟩ := deep.model
  exact (e.cap_model p deep.size).answers small conn disk

theorem Seam.colour (e : Seam H A B z z') (a : Deep H A z) (b : Deep H B z')
    (small : Supply H) (conn : H.Connected)
    (l : PlanarCuts (erase H (· ∉ kept B z')) z)
    (r : PlanarCuts (erase H (· ∉ kept A z)) z') :
    ∃ c, Vertex.Proper H c := by
  obtain ⟨p,q,m,n,h⟩ := agree (e.expected b small conn l) (e.flip.expected a small conn r)
  exact e.glue m n h

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
