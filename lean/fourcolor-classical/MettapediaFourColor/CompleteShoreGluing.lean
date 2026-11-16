import MettapediaFourColor.FivePortSideSupport
import Mettapedia.GraphTheory.FourColor.GoertzelV24VertexSideReassembly

/-!
# Complete original shore fields glue across their literal edge mates

The two colourings agree at every actual crossing edge. Their union is
alpha-invariant, nonzero and proper at every original vertex, so it descends
to an edge colouring of the original rotation system.
-/
namespace FourColor.CompleteShoreGluing

open Mettapedia.GraphTheory.FourColor
open GoertzelV24RotationCutDartDecomposition TubeSlab
open GoertzelV24TwoEdgeCutMinimality GoertzelV24RotationDartColoring

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop)

def opposite : BoundaryDart RS keep ≃ BoundaryDart RS (fun v => ¬ keep v) where
  toFun p := ⟨⟨RS.alpha p.val.val,p.property⟩,by
    rw [RS.alpha_involutive]
    exact not_not_intro p.val.property⟩
  invFun p := ⟨⟨RS.alpha p.val.val,not_not.mp p.property⟩,by
    rw [RS.alpha_involutive]
    exact p.val.property⟩
  left_inv p := Subtype.ext (Subtype.ext (RS.alpha_involutive _))
  right_inv p := Subtype.ext (Subtype.ext (RS.alpha_involutive _))

theorem glue (left : SideColoring RS keep) (right : SideColoring RS (fun v => ¬ keep v))
    (seam : ∀ p : BoundaryDart RS keep,
      left.color p.val = right.color ((opposite RS keep) p).val) :
    RotationSystemTaitColorable RS := by
  let colour : RS.D → FivePortLayerWitness.NativeColour := fun d =>
    if inside : keep (RS.vertOf d) then left.color ⟨d,inside⟩ else right.color ⟨d,inside⟩
  have onLeft (d : RS.D) (inside : keep (RS.vertOf d)) :
      colour d = left.color ⟨d,inside⟩ := by simp only [colour,dite_eq_left inside]
  have onRight (d : RS.D) (outside : ¬ keep (RS.vertOf d)) :
      colour d = right.color ⟨d,outside⟩ := by simp only [colour,dite_eq_right outside]
  have edge : ∀ d, colour (RS.alpha d) = colour d := by
    intro d
    by_cases first : keep (RS.vertOf d)
    · by_cases second : keep (RS.vertOf (RS.alpha d))
      · rw [onLeft _ second,onLeft _ first]
        exact left.alpha_internal ⟨d,first⟩ second
      · rw [onRight _ second,onLeft _ first]
        exact (seam ⟨⟨d,first⟩,second⟩).symm
    · by_cases second : keep (RS.vertOf (RS.alpha d))
      · rw [onLeft _ second,onRight _ first]
        have joined := seam ⟨⟨RS.alpha d,second⟩,by
          rw [RS.alpha_involutive]
          exact first⟩
        have mate : ((opposite RS keep) ⟨⟨RS.alpha d,second⟩,by
            rw [RS.alpha_involutive]
            exact first⟩).val = (⟨d,first⟩ : RetainedDart RS (fun v => ¬ keep v)) :=
          Subtype.ext (RS.alpha_involutive d)
        exact joined.trans (congrArg right.color mate)
      · rw [onRight _ second,onRight _ first]
        exact right.alpha_internal ⟨d,first⟩ second
  have proper : ∀ {d e : RS.D}, RS.vertOf d = RS.vertOf e → d ≠ e → colour d ≠ colour e := by
    intro d e same different
    by_cases first : keep (RS.vertOf d)
    · have second : keep (RS.vertOf e) := same ▸ first
      rw [onLeft _ first,onLeft _ second]
      exact left.proper _ _ same (fun equal => different (congrArg Subtype.val equal))
    · have second : ¬ keep (RS.vertOf e) := same ▸ first
      rw [onRight _ first,onRight _ second]
      exact right.proper _ _ same (fun equal => different (congrArg Subtype.val equal))
  have nonzero : ∀ d, colour d ≠ 0 := by
    intro d
    by_cases inside : keep (RS.vertOf d)
    · rw [onLeft _ inside]
      exact left.ne_zero _
    · rw [onRight _ inside]
      exact right.ne_zero _
  exact ⟨edgeColoringOfDartColor RS colour edge proper,
    edgeColoringOfDartColor_isTait RS colour edge proper nonzero⟩

end
end FourColor.CompleteShoreGluing
