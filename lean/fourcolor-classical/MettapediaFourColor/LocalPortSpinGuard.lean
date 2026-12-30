import MettapediaFourColor.LocalPortSpinPaths
import MettapediaFourColor.LocalPortSpinTravel

/-!
# The exact two choices in each picture
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

def prior (i : Fin 4) : Point n → Ink :=
  if i = 0 then before 3 ∘ (spin n).symm else before (i-1)

def oldFace (i : Fin 4) : Base → Ink :=
  if i = 0 then face 3 ∘ spinA.symm else face (i-1)

theorem prior_foot (i : Fin 4) (x : Base) : prior i (foot (n := n) x) = oldFace i x := by
  fin_cases i <;> rfl

theorem return_step (h : Bounds H) (i : Fin 4) : Vertex.Step H (before i) (prior i) := by
  fin_cases i
  · have t := pulled (spin n).symm (reverse (proper h.forwards 3) (single h.forwards 3))
    have d : pull (spin n).symm (pull (spin n) H) = H := by
      ext x y
      change H.Adj (spin n ((spin n).symm x)) (spin n ((spin n).symm y)) ↔ H.Adj x y
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rw [next_zero,d,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at t
    exact t
  · exact reverse (proper h 0) (single h 0)
  · exact reverse (proper h 1) (single h 1)
  · exact reverse (proper h 2) (single h 2)

def chords (i : Fin 4) : Edges Base :=
  [(rowAt i 1,rowAt i 3),(rowAt i 1,rowAt i 4)]

theorem links (h : Bounds H) (i : Fin 4) {x y : Base} (k : wire (chords i) x y) :
    linked H i x y := by
  have a : linked H i (rowAt i 1) (rowAt i 3) := by
    fin_cases i
    · exact line03 h
    · exact line13 h
    · exact line23 h
    · exact line33 h
  have b : linked H i (rowAt i 1) (rowAt i 4) := by
    fin_cases i
    · exact line04 h
    · exact line14 h
    · exact line24 h
    · exact line34 h
  simp only [wire,chords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact a
  · exact b
  · exact a.symm
  · exact b.symm

def sides : Edges Base := [(1,2),(2,3),(3,4),(4,5),(5,1)]

set_option maxRecDepth 8192 in
theorem sides_in : ∀ e ∈ sides, wire core e.1 e.2 := by decide +kernel

theorem choices : ∀ i j c, face i (lip j) ≠ c →
    nextFace i (lip j) = c ∨ oldFace i (lip j) = c ∨
    ∃ k, face i (lip k) = c ∧
      (wire sides (lip j) (lip k) ∨ wire (chords i) (lip j) (lip k)) := by
  decide +kernel

theorem guarded (h : Bounds H) (i : Fin 4) : Guard H Rim (before i) (after i) (prior i) := by
  rintro _ c ⟨j,rfl⟩ d
  rw [prior_foot]
  rcases choices i j c d with u|u|⟨k,rfl,f⟩
  · exact .inl u
  · exact .inr (.inl u)
  refine .inr (.inr ⟨_,⟨k,rfl⟩,rfl,?_⟩)
  rcases f with w|t
  · have m : wire core (lip j) (lip k) := by
      rcases w with m|m
      · exact sides_in _ m
      · exact (sides_in _ m).symm
    exact ((h.on_base i).step ⟨m,rfl⟩).reachable
  · exact links h _ t

end
end FourColor.Augment.Local.Port.Vertex.Spin
