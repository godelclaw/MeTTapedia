import MettapediaFourColor.LocalPortSwirlPaths
import MettapediaFourColor.LocalPortSpinLast

/-!
# Every move that changes one rim site is a turn or its inverse
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

theorem return_step (h : Bounds H) (i : Fin 4) : Vertex.Step H (before i) (prior i) := by
  fin_cases i
  · have t := Spin.pulled shift.symm (Spin.reverse (proper h.forward 3) (single h.forward 3))
    have inv : pull shift.symm (pull shift H) = H := by
      ext x y
      change H.Adj (shift (shift.symm x)) (shift (shift.symm y)) ↔ H.Adj x y
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    have a : after 3 = before 0 ∘ shift := rfl
    rw [a,inv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at t
    exact t
  · exact Spin.reverse (proper h 0) (single h 0)
  · exact Spin.reverse (proper h 1) (single h 1)
  · exact Spin.reverse (proper h 2) (single h 2)

def sides : Edges Pt := [(1,2),(2,3),(3,4),(4,5),(5,1)]

set_option maxRecDepth 8192 in
theorem sides_in : ∀ e ∈ sides, wire core e.1 e.2 :=
  on_list sides (fun e => wire core e.1 e.2) (by decide +kernel)

theorem choices : ∀ i j c, before i (site j) ≠ c →
    after i (site j) = c ∨ prior i (site j) = c ∨
    ∃ k, before i (site k) = c ∧
      (wire sides (site j) (site k) ∨ wire (chords i) (site j) (site k)) := by
  decide +kernel

theorem protected_rim (h : Bounds H) (i : Fin 4) :
    Spin.Guard H Rim (before i) (after i) (prior i) := by
  rintro _ c ⟨j,rfl⟩ d
  rcases choices i j c d with u|u|⟨k,rfl,f⟩
  · exact .inl u
  · exact .inr (.inl u)
  refine .inr (.inr ⟨_,⟨k,rfl⟩,rfl,?_⟩)
  rcases f with w|t
  · have m : wire core (site j) (site k) := by
      rcases w with m|m
      · exact sides_in _ m
      · exact (sides_in _ m).symm
    exact ((draw h i).step ⟨m,rfl⟩).reachable
  exact links h _ t

theorem go (h : Bounds H) (i : Fin 4) : Solitary H Rim (before i) (after i) := by
  have b : ∀ j, ∃ k, before j (site k) ≠ after j (site k) ∧
      ∀ l, before j (site l) ≠ after j (site l) → l = k := by decide +kernel
  obtain ⟨k,t,d⟩ := b i
  refine ⟨single h i,_,⟨⟨k,rfl⟩,t⟩,?_⟩
  rintro _ ⟨⟨j,rfl⟩,e⟩
  exact congrArg site (d _ e)

theorem back (h : Bounds H) (i : Fin 4) : Solitary H Rim (before i) (prior i) := by
  have b : ∀ j, ∃ k, before j (site k) ≠ prior j (site k) ∧
      ∀ l, before j (site l) ≠ prior j (site l) → l = k := by decide +kernel
  obtain ⟨k,t,d⟩ := b i
  refine ⟨return_step h i,_,⟨⟨k,rfl⟩,t⟩,?_⟩
  rintro _ ⟨⟨j,rfl⟩,e⟩
  exact congrArg site (d _ e)

end
end FourColor.Augment.Local.Port.Vertex.Swirl
