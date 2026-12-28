import MettapediaFourColor.LocalPortDiameterPins
import MettapediaFourColor.LocalPortDiameterMask

/-!
# One bond with a consistent bit on all six sites
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

def Offered (t : Pins) (i j : Fin 6) := t 1 ≠ t 2 ∧ t 4 ≠ t 5 ∧ Row t i j

def Passage (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ t i j u, Offered t i j ∧ Bond H (z i) (z j) u ∧ Clear (testGraph H p z u t)

theorem transport {t : Pins} {c : W → F2} (diff : ∀ i j, t i ≠ t j → c (z i) ≠ c (z j))
    (offered : Offered t i j) : Row (c ∘ z) i j := by
  obtain ⟨neq,_,r⟩ := offered
  have eq (k l) : c (z k) = c (z l) ↔ t k = t l := by
    refine ⟨fun h => Classical.byContradiction fun n => diff _ _ n h,fun h => ?_⟩
    obtain ⟨m,ne⟩ : ∃ m, t k ≠ t m := by
      by_cases a : t k = t 1
      · exact ⟨2,a ▸ neq⟩
      exact ⟨1,a⟩
    exact (show ∀ x y a : F2, x ≠ a → y ≠ a → x = y by decide +kernel) _ _ _
      (diff _ _ ne) (diff _ _ (h ▸ ne))
  simpa only [Row,Cases,Function.comp_apply,ne_eq,eq] using r

theorem read_passage (inj : Function.Injective z) (hp : Vertex.Proper H p)
    (test : Passage H p z) :
    ∃ q, Round H p q (ink 3) ∧ triggers H z q := by
  obtain ⟨t,i,j,u,row,side,clear⟩ := test
  obtain ⟨c,ok⟩ := (clear_iff _).mp clear
  have sep : Moment.Chamber.Layer.Batch.Separates H p (ink 3) c :=
    fun _ _ e => ok (.inl e)
  obtain ⟨q,m,read⟩ := Moment.Chamber.Layer.Batch.realize hp (show ink 3 ≠ 0 by decide +kernel)
    (show ink 1 ≠ 0 by decide +kernel) (show ink 3 ≠ ink 1 by decide +kernel) sep
  have diff (k l) (d : t k ≠ t l) : c (z k) ≠ c (z l) :=
    ok (.inr (.inr ⟨fun e => d (congrArg t (inj e)),k,l,rfl,rfl,d⟩))
  have pin : bits (q ∘ z) = c ∘ z := funext fun _ => read _
  refine ⟨q,m,i,j,pin.symm ▸ transport diff row,fun path => side.split ?_⟩
  change (chains H q (ink 1)).Reachable (z i) (z j) at path
  have sub : chains H q (ink 1) ≤ graph H u := by
    intro x y e
    have same := (show ∀ a b : Ink, a+b = ink 1 →
      bit (ink 1) a = bit (ink 1) b by decide +kernel) _ _ e.2
    rw [read,read] at same
    exact ⟨e.1,Classical.byContradiction fun n => ok (.inr (.inl ⟨e.1,n⟩)) same⟩
  exact Moment.Chamber.Layer.mono (path.mono sub)

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
