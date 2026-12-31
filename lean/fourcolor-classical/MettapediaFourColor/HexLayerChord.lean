import MettapediaFourColor.HexLayerSide

/-!
# Shortcuts in the new path would cross a short filled cycle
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

variable [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
    (s : Strip H A B z y)
include geo s

theorem Strip.shortcut (i : Fin 6) : ¬ H.Adj (y i) (y (i + 1 + 1)) := by
  intro h
  have u := s.across i (i + 1 + 1)
  have v := s.across (i + 1) i
  have a := geo.four_cycle_chord _ _ _ _ (s.left i).symm (s.cut.rim i)
    (s.right (i + 1)) h.symm v.symm u
  rcases a with b|b
  · exact (show ∀ i : Fin 6, ¬ (i + 1 = i ∨ i = i + 1 + 1) by decide +kernel)
      i ((s.hits _ _).mp b.symm)
  exact (show ∀ i : Fin 6, ¬ (i = i + 1 + 1 ∨ i + 1 + 1 = i + 1) by decide +kernel)
    i ((s.hits _ _).mp b)

theorem Strip.longcut (r : Ribbon H A z) (wide : Wide H A z 1) :
    ¬ H.Adj (y 0) (y 3) := by
  intro h
  have n : ¬ H.Adj (z 0) (y 3) := fun e => (by decide : ¬ ((0 : Fin 6) = 3 ∨ (3 : Fin 6) = 0 + 1))
    ((s.hits 3 0).mp e)
  have b : ¬ H.Adj (z 1) (y 3) := fun e => (by decide : ¬ ((1 : Fin 6) = 3 ∨ (3 : Fin 6) = 1 + 1))
    ((s.hits 3 1).mp e)
  obtain ⟨t,t1,t2,t0,t3⟩ := Height.Flood.across geo (s.cut.rim 0).symm (s.cut.rim 1)
    (s.right 2) (s.left 0) h.symm (s.across _ _) (s.across _ _) (s.across _ _) n b
    (short_chord s.cut (by decide) (by decide))
  have inA : t ∈ A := by
    by_contra v
    exact s.cut.gap 0 (s.cut.rim 0) t0 (s.cut.outside _).1 (s.cut.outside _).2
      v (fun k => s.cut.cut (s.inside _) k t3) t1
  exact span s.cut geo wide r inA t0 t2

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
