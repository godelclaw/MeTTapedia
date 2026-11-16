import MettapediaFourColor.FiveCycleCapRealization
import MettapediaFourColor.EulerianSimpleColouring
import Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount

/-!
# Complete cap incidences from a literal five-cycle and its original ports

The five vertices enumerate the whole shore. At each cubic vertex the
two cycle edges and original exiting dart are distinct and exhaust the
ambient star. This constructs the exact cap realization geometrically.
-/
namespace FourColor.FiveCycleCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (keep : V → Prop)

structure Geometry where
  vertices : Fin 5 ≃ {v // keep v}
  ports : Fin 5 ≃ BoundaryDart data.toRotationSystem keep
  ports_at : ∀ i, (ports i).val.val.fst = (vertices i).val
  adjacent : ∀ i, G.Adj (vertices i).val (vertices (i+1)).val
  degree : ∀ v, keep v → G.degree v = 3

def coordinate : CycleCap.AllDart 5 ≃ Fin 5 × Fin 3 where
  toFun
    | .inl (i,false) => (i,1)
    | .inl (i,true) => (i-1,2)
    | .inr (.inl e) => nomatch e
    | .inr (.inr i) => (i,0)
  invFun
    | (i,0) => .inr (.inr i)
    | (i,1) => .inl (i,false)
    | (i,2) => .inl (i+1,true)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

namespace Geometry
variable {data keep} (C : Geometry data keep)

theorem vertex_injective : Function.Injective (fun i => (C.vertices i).val) := by
  intro i j same
  exact C.vertices.injective (Subtype.ext same)

theorem previous (i : Fin 5) : G.Adj (C.vertices i).val (C.vertices (i-1)).val := by
  simpa using (C.adjacent (i-1)).symm

def star (i : Fin 5) : Fin 3 → G.Dart
  | 0 => (C.ports i).val.val
  | 1 => ⟨((C.vertices i).val,(C.vertices (i-1)).val),C.previous i⟩
  | 2 => ⟨((C.vertices i).val,(C.vertices (i+1)).val),C.adjacent i⟩

theorem star_fst (i : Fin 5) (j : Fin 3) : (C.star i j).fst = (C.vertices i).val := by
  fin_cases j
  · exact C.ports_at i
  · rfl
  · rfl

theorem star_injective : Function.Injective (fun p : Fin 5 × Fin 3 => C.star p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  have indices : i = j := C.vertex_injective (by
    simpa only [C.star_fst] using congrArg (fun d : G.Dart => d.fst) same)
  subst j
  have targets := congrArg (fun d : G.Dart => d.snd) same
  have exitsPrevious : (C.ports i).val.val.snd ≠ (C.vertices (i-1)).val := by
    intro equal
    apply (C.ports i).property
    change keep (C.ports i).val.val.snd
    rw [equal]
    exact (C.vertices (i-1)).property
  have exitsNext : (C.ports i).val.val.snd ≠ (C.vertices (i+1)).val := by
    intro equal
    apply (C.ports i).property
    change keep (C.ports i).val.val.snd
    rw [equal]
    exact (C.vertices (i+1)).property
  have different : (i-1 : Fin 5) ≠ i+1 := by
    have finite : ∀ i : Fin 5, i-1 ≠ i+1 := by decide +kernel
    exact finite i
  have neighbours := C.vertex_injective.ne different
  fin_cases a <;> fin_cases b
  all_goals simp only [star] at targets
  all_goals first
    | rfl
    | exact (exitsPrevious targets).elim
    | exact (exitsPrevious targets.symm).elim
    | exact (exitsNext targets).elim
    | exact (exitsNext targets.symm).elim
    | exact (neighbours targets).elim
    | exact (neighbours targets.symm).elim

def retained (p : Fin 5 × Fin 3) : RetainedDart data.toRotationSystem keep :=
  ⟨C.star p.1 p.2,by
    change keep (C.star p.1 p.2).fst
    rw [C.star_fst]
    exact (C.vertices p.1).property⟩

include C in
theorem retained_card : Fintype.card (RetainedDart data.toRotationSystem keep) = 15 := by
  have vertices : (Finset.univ.filter keep).card = 5 := by
    have count := Fintype.card_congr C.vertices
    rw [Fintype.card_fin,Fintype.card_subtype] at count
    exact count.symm
  rw [GraphShoreIncidenceCount.retained_degree_sum]
  calc
    _ = ∑ v ∈ Finset.univ.filter keep, 3 := by
      apply Finset.sum_congr rfl
      intro v member
      exact (EulerianSimpleColouring.degree G data v).trans
        (C.degree v (Finset.mem_filter.mp member).2)
    _ = 15 := by simp [vertices]

theorem retained_bijective : Function.Bijective C.retained := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b same
    exact C.star_injective
      (congrArg (fun d : RetainedDart data.toRotationSystem keep => d.val) same)
  · rw [C.retained_card]
    decide +kernel

def darts : CycleCap.AllDart 5 ≃ RetainedDart data.toRotationSystem keep :=
  coordinate.trans (Equiv.ofBijective C.retained C.retained_bijective)

def realization : FiveCycleCapRealization.Realization data keep where
  vertex i := (C.vertices i).val
  vertex_injective := C.vertex_injective
  darts := C.darts
  based := by
    intro d
    change (C.star (coordinate d).1 (coordinate d).2).fst = _
    rw [C.star_fst]
    cases d with
    | inl edge => cases edge with | mk i b => cases b <;> rfl
    | inr port => cases port with
      | inl empty => exact nomatch empty
      | inr i => rfl
  flip := by
    rintro ⟨i,b⟩
    cases b <;> apply SimpleGraph.Dart.ext <;>
      simp [darts,retained,coordinate,star,CycleCap.flip,SimpleGraph.Dart.symm]
  exits i := (C.ports i).property

end Geometry
end
end FourColor.FiveCycleCapGeometry
