import MettapediaFourColor.LocalPortFloodSevenIsolated

/-!
# The anchor with two free flanks cannot be an end of a clasp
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
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k} {A B : Set (Fin k)}

theorem solo_triangle : Alternatives arcEight := by
  let opt : OptionAt arcEight (third 8) :=
    ⟨rim8_test.test,rim8_test.pins,rim8_test.sides,tri_strategy⟩
  refine ⟨_,_,opt,opt,?_⟩
  intro X R z v
  left
  rintro ⟨a,b,i,j,u,w,_,_,_,_,e,f,_,_,n,_,_,l,r,_⟩
  have far : ∀ a b i j : Fin 8, a ∈ third 8 → b ∈ third 8 →
      SharedFlank (· ∈ third 8) a → SharedFlank (· ∈ third 8) b →
      Near a i → Near b j → Near i j → False := by
    unfold SharedFlank Arc Near
    simp only [third,Set.mem_ofPred_eq]
    decide +kernel
  exact far a b i j u w l r e f n

end Flood

end
end FourColor.Augment.Local.Port.Height
