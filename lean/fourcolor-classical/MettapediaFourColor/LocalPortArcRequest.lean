import MettapediaFourColor.LocalPortArcSeven

/-!
# Requesting an exchange on a shortened boundary

Each reply is either an explicit filling (boundary, centre and
petals) or a call to a previously proved repair. Every possible
return must admit one of those replies. A cut moves whole
components in the original exterior.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
namespace Arc

open Crown (ink)
variable {n s : ℕ} {O : Layout n (s + 2)} {w : Word (s + 2)}

abbrev within (O : Layout n (s + 2)) (r : ℕ × ℕ) :=
  Good O (digits r.1) (ink (r.2 / 10^(n+5))) (digits r.2)

theorem request (a : Ink) (i : Fin (s + 2)) (done : List (ℕ × ℕ)) (later : List ℕ)
    (legal : a ≠ 0 ∧ Turn w a i)
    (cover : ∀ j, GoodEnd w a i j →
      Give w a i j i j ((done.map Prod.fst ++ later).map digits))
    (ok : (done.all fun r => decide (within O r)) = true)
    (more : ∀ d ∈ later, Reaches (Ready O) (digits d)) :
    Reaches (Ready O) w := by
  refine singleCut legal.1 legal.2 cover ?_
  intro t ht
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp h with dh|dh
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp dh
    exact stop ⟨_,_,of_decide_eq_true (List.all_eq_true.mp ok _ hr)⟩
  exact more _ dh

end Arc
end
end FourColor.Augment.Local.Port.Wheel
