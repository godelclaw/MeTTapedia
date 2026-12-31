import MettapediaFourColor.HexEarPin
import MettapediaFourColor.ShoreBoth

/-!
# Finding the two hexagons from one narrow rim position
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

theorem Pivot.seam (s : Fence H A B z) (p : Pivot H A z 0 x) :
    Seam H (A \ {x}) B (replace z 0 x) z := by
  refine ⟨(p.move s).symm,?_,fun _ h => beside h,?_⟩
  · have all : Insert.insert x (A \ {x}) = A := by
      ext v
      constructor
      · rintro (rfl|m)
        · exact p.inside
        exact m.1
      intro h
      by_cases d : v = x
      · exact .inl d
      exact .inr ⟨h,d⟩
    rw [at_pivot,all]
    exact s
  · rw [at_pivot]; exact p.link.symm

theorem detect [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Fence H A B z) (conn : H.Connected)
    (a : 4 ≤ A.ncard) (b : B.Nonempty) (i : Fin 6) (n : ¬ Wide H A z i) :
    ∃ S Z Y, 3 ≤ S.ncard ∧ Seam H S B Z Y := by
  have t := s.shift i
  have large : A.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have r := t.full conn geo.cyclic geo.triangular large b
  have narrow : ¬ Wide H A (fun j => z (i + j)) 0 := by
    simpa [Wide] using n
  obtain ⟨v,p⟩ := pin geo t (r.connected t conn) (by omega) r 0 narrow
  refine ⟨_,_,_,?_,p.seam t⟩
  rw [Set.ncard_sdiff_singleton_of_mem p.inside]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
