import MettapediaFourColor.HexBeltSupply
import MettapediaFourColor.ShoreNative

/-!
# An arbitrary pair of caps separated by twelve alternating contacts
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {K : Set W} {X Y : Fin 6 → W}
variable (s : Belt H K X Y)
include s

theorem Belt.glue {x y : Rim} (l : Available H K X x) (r : Available H Kᶜ Y y)
    (join : Together x y) : ∃ c, Vertex.Proper H c := by
  obtain ⟨q,f,rfl⟩ := l
  obtain ⟨p,g,rfl⟩ := r
  obtain ⟨σ,paired⟩ := join
  refine ⟨_,(Shores.join_iff f g σ).mpr ?_⟩
  rintro a ⟨i,j,u,v,h,rfl,t⟩
  obtain ⟨k,e,rfl⟩ := (s.cut u v).mp h
  rcases e with rfl|rfl
  · exact (paired k).1 t.symm
  exact (paired k).2 t.symm

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (con : H.Connected)
  (small : Region.Supply H)
include geo con small

theorem Belt.force (j : Fin 6) : ∃ x, Available H K X x ∧ Opp x j := by
  obtain ⟨_,⟨q,f,rfl⟩,h⟩ := (s.rotate j).opposite geo con small
  refine ⟨_,⟨q,f,rfl⟩,?_⟩
  simpa only [Opp,Function.comp_apply,rot,add_zero,zero_add] using h

theorem Belt.colour : ∃ c, Vertex.Proper H c := by
  obtain ⟨_,⟨q,f,rfl⟩,h⟩ := (s.rotate 1).triangle geo con small
  obtain ⟨_,_,u,v,p⟩ := enough s.proper s.turn.proper (s.turn.triangle geo con small)
    ⟨_,⟨q,f,rfl⟩,h⟩ (s.force geo con small) (s.turn.force geo con small 1)
  exact s.glue u v p

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
