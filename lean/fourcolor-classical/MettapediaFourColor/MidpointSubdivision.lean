import MettapediaFourColor.EvenWheelBoundaryReading
import MettapediaFourColor.EulerianDartGeometry
import MettapediaFourColor.EulerianSimpleColouring
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSpliceConstructor

/-!
# Opposite corners recognize coarse darts inside a spherical triangulation

A coarse dart is the actual fine dart from a marked corner to a midpoint.
The opposite corner across the midpoint determines edge reversal.
Turning at a corner is unchanged. The coarse face permutation embeds
into the fine face permutation on the middle triangle.
-/
namespace FourColor.MidpointSubdivision

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSpliceConstructor
open ExceptionalOverlap EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (rotation : Data G)

/-- Each edge midpoint has two corners, in opposite slots of its actual six-star. -/
structure Pattern (marks : V → Prop) : Prop where
  degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6
  midpoint_six : ∀ v, ¬ marks v → G.degree v = 6
  separate : ∀ {v w}, G.Adj v w → marks v → ¬ marks w
  touches : ∀ v, ¬ marks v → ∃ w, G.Adj v w ∧ marks w
  opposite : ∀ d : G.Dart, marks d.fst → ∀ i : Fin 6,
    marks (((rotation.vertexRotation ^ i.val) d.symm).snd) ↔ i = 0 ∨ i = 3

abbrev Vertex (marks : V → Prop) := {v : V // marks v}
abbrev Dart (marks : V → Prop) := {d : G.Dart // marks d.fst}

variable {marks : V → Prop}
variable (P : Pattern rotation marks) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "spin" => rotation.vertexRotation
local notation "face" => rotation.toRotationSystem.phi

def source (d : Dart (G := G) marks) : Vertex marks := ⟨d.val.fst,d.property⟩

def near (d : Dart (G := G) marks) : V := d.val.snd

omit [DecidableEq V] in
include P in
theorem near_midpoint (d : Dart (G := G) marks) : ¬ marks (near d) :=
  P.separate d.val.adj d.property

omit [DecidableEq V] in
include P in
theorem near_six (d : Dart (G := G) marks) : G.degree (near d) = 6 :=
  P.midpoint_six _ (near_midpoint rotation P d)

omit [DecidableEq V] in
include P in
theorem near_contact (v : V) (midpoint : ¬ marks v) :
    ∃ d : Dart (G := G) marks, near d = v := by
  obtain ⟨w,edge,corner⟩ := P.touches v midpoint
  exact ⟨⟨⟨(w,v),edge.symm⟩,corner⟩,rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem spin_add (a b : ℕ) (d : G.Dart) :
    (spin ^ a) ((spin ^ b) d) = (spin ^ (a + b)) d := by
  rw [pow_add,Equiv.Perm.mul_apply]

omit [Fintype V] [DecidableEq V] in
private theorem spin_one (d : G.Dart) : (spin ^ (1 : ℕ)) d = spin d := by rw [pow_one]

def other (d : Dart (G := G) marks) : Dart (G := G) marks :=
  ⟨((spin ^ (3 : ℕ)) d.val.symm).symm,
    (P.opposite d.val d.property 3).mpr (Or.inr rfl)⟩

omit [DecidableEq V] in
theorem other_near (d : Dart (G := G) marks) : near (other rotation P d) = near d :=
  FacialStarCompletion.pow_fst rotation d.val.symm 3

include P sphere in
theorem period (d : Dart (G := G) marks) : (spin ^ (6 : ℕ)) d.val.symm = d.val.symm := by
  rw [← near_six rotation P d]
  exact FacialStarCompletion.pow_degree rotation sphere.cyclic d.val.symm

include sphere in
theorem other_other (d : Dart (G := G) marks) : other rotation P (other rotation P d) = d := by
  apply Subtype.ext
  change ((spin ^ (3 : ℕ)) ((spin ^ (3 : ℕ)) d.val.symm).symm.symm).symm = _
  rw [SimpleGraph.Dart.symm_symm,spin_add,period rotation P sphere,
    SimpleGraph.Dart.symm_symm]

include sphere in
theorem source_other_ne (d : Dart (G := G) marks) : source d ≠ source (other rotation P d) := by
  intro equal
  have both : d.val.symm = (spin ^ (3 : ℕ)) d.val.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (FacialStarCompletion.pow_fst rotation d.val.symm 3).symm
      (congrArg Subtype.val equal)
  have values := WheelNeighborhood.neighbor_injective (n := 6) rotation d.val.symm
    sphere.cyclic (near_six rotation P d) (by decide) (a₁ := 0) (a₂ := 3)
    (congrArg (fun a : G.Dart => a.snd) both)
  exact (by decide : (0 : Fin 6) ≠ 3) values

def turn : Equiv.Perm (Dart (G := G) marks) :=
  (spin).subtypePerm (fun d => by rw [rotation.vertexRotation_fst])

def next (d : Dart (G := G) marks) : Dart (G := G) marks := turn rotation (other rotation P d)

omit [DecidableEq V] in
theorem next_source (d : Dart (G := G) marks) :
    source (next rotation P d) = source (other rotation P d) :=
  Subtype.ext (rotation.vertexRotation_fst _)

/-- The fine dart on the middle triangle reached by the coarse directed edge. -/
def middle (d : Dart (G := G) marks) : G.Dart := (spin ^ (2 : ℕ)) d.val.symm

omit [Fintype V] [DecidableEq V] in
theorem middle_injective : Function.Injective (middle rotation (marks := marks)) := by
  intro d e equal
  apply Subtype.ext
  exact congrArg SimpleGraph.Dart.symm (((spin ^ (2 : ℕ)).injective equal))

omit [Fintype V] [DecidableEq V] in
theorem middle_source (d : Dart (G := G) marks) : (middle rotation d).fst = near d :=
  FacialStarCompletion.pow_fst rotation d.val.symm 2

include sphere in
theorem fine_cube (d : G.Dart) : face (face (face d)) = d :=
  EulerianDartGeometry.triangular rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere) d

include sphere in
theorem middle_next (d : Dart (G := G) marks) :
    middle rotation (next rotation P d) = face (middle rotation d) := by
  let x := middle rotation d
  let y := (spin ^ (3 : ℕ)) d.val.symm
  have advance : face x.symm = y := by
    change spin ((spin ^ (2 : ℕ)) d.val.symm) = y
    rw [← spin_one rotation,spin_add]
  have edge : (next rotation P d).val = face y := rfl
  have step : face (face y) = x.symm := by
    apply rotation.toRotationSystem.phi.injective
    rw [fine_cube rotation sphere,advance]
  change (spin ^ (2 : ℕ)) (next rotation P d).val.symm = _
  rw [edge,pow_succ',Equiv.Perm.mul_apply,pow_one]
  change spin (face (face y)) = _
  rw [step]
  rfl

include sphere in
theorem middle_target (d : Dart (G := G) marks) :
    (middle rotation d).snd = near (next rotation P d) := by
  rw [← middle_source rotation (next rotation P d),middle_next rotation P sphere]
  exact (rotation.vertexRotation_fst (middle rotation d).symm).symm

include sphere in
theorem next_cube (d : Dart (G := G) marks) :
    next rotation P (next rotation P (next rotation P d)) = d := by
  apply middle_injective rotation
  rw [middle_next rotation P sphere, middle_next rotation P sphere, middle_next rotation P sphere,
    fine_cube rotation sphere]

def raw (root : Dart (G := G) marks) : RewiredDartSystem (Vertex marks) (Dart (G := G) marks) where
  vertOf := source
  alpha := ⟨other rotation P,other rotation P,other_other rotation P sphere,
    other_other rotation P sphere⟩
  rho := turn rotation
  alpha_involutive := other_other rotation P sphere
  alpha_fixfree d same := source_other_ne rotation P sphere d (congrArg source same).symm
  vert_rho d := Subtype.ext (rotation.vertexRotation_fst d.val)
  outer := root
  no_self_loops := source_other_ne rotation P sphere

abbrev coarse (root : Dart (G := G) marks) : RotationSystem (Vertex marks)
    (raw rotation P sphere root).Edge := (raw rotation P sphere root).toRotationSystem

include sphere in
theorem coarse_cyclic (root : Dart (G := G) marks) :
    VertexRotationCyclic (coarse rotation P sphere root) := by
  intro d e same
  have vertices : d.val.fst = e.val.fst := congrArg Subtype.val same
  obtain ⟨n,_,steps⟩ := FacialStarCompletion.covers rotation sphere.cyclic d.val e.val vertices.symm
  use (n : ℤ)
  rw [zpow_natCast]
  apply Subtype.ext
  have value (k : ℕ) : (((turn rotation ^ k) d).val : G.Dart) = (spin ^ k) d.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply]
      change spin (((turn rotation ^ k) d).val) = _
      rw [ih]
  exact (value n).trans steps

include P sphere in
private theorem first_turn_middle (d : Dart (G := G) marks) :
    ∃ e : Dart (G := G) marks, middle rotation e = (spin d.val.symm).symm := by
  let a := face (face d.val)
  have same : a.snd = d.val.fst := by
    have atSource := congrArg (fun b : G.Dart => b.fst) (fine_cube rotation sphere d.val)
    exact (rotation.vertexRotation_fst a.symm).symm.trans atSource
  let e : Dart (G := G) marks := ⟨a.symm,by change marks a.snd; rw [same]; exact d.property⟩
  refine ⟨other rotation P e,?_⟩
  have lift : spin ((spin d.val.symm).symm) = a := rfl
  change (spin ^ (2 : ℕ)) ((spin ^ (3 : ℕ)) e.val.symm).symm.symm = _
  rw [SimpleGraph.Dart.symm_symm,spin_add]
  apply (spin).injective
  rw [← spin_one, spin_add, period rotation P sphere e]
  exact lift.symm

include P sphere in
/-- Every fine midpoint edge belongs to an oriented middle triangle. -/
theorem midpoint_edge (a : G.Dart) (offFirst : ¬ marks a.fst)
    (offSecond : ¬ marks a.snd) :
    ∃ d : Dart (G := G) marks, middle rotation d = a ∨ middle rotation d = a.symm := by
  obtain ⟨d,hit⟩ := near_contact rotation P a.fst offFirst
  obtain ⟨k,bound,same⟩ := FacialStarCompletion.covers rotation sphere.cyclic d.val.symm a
    hit.symm
  change k < G.degree (near d) at bound
  rw [near_six rotation P d] at bound
  have neither (i : Fin 6) (eq : i.val = k) (side : i = 0 ∨ i = 3) : False := by
    have corner := (P.opposite d.val d.property i).mpr side
    rw [eq,same] at corner
    exact offSecond corner
  have zero : k ≠ 0 := fun h => neither 0 h.symm (Or.inl rfl)
  have three : k ≠ 3 := fun h => neither 3 h.symm (Or.inr rfl)
  have cases : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · obtain ⟨e,edge⟩ := first_turn_middle rotation P sphere d
    rw [pow_one] at same
    exact ⟨e,Or.inr (edge.trans (congrArg SimpleGraph.Dart.symm same))⟩
  · exact ⟨d,Or.inl same⟩
  · have forward : spin (other rotation P d).val.symm = a := by
      change spin ((spin ^ (3 : ℕ)) d.val.symm).symm.symm = _
      rw [SimpleGraph.Dart.symm_symm,← spin_one,spin_add]
      exact same
    obtain ⟨e,edge⟩ := first_turn_middle rotation P sphere (other rotation P d)
    exact ⟨e,Or.inr (edge.trans (congrArg SimpleGraph.Dart.symm forward))⟩
  · exact ⟨other rotation P d,Or.inl (by
      change (spin ^ (2 : ℕ)) ((spin ^ (3 : ℕ)) d.val.symm).symm.symm = _
      rw [SimpleGraph.Dart.symm_symm,spin_add]
      exact same)⟩

include sphere in
theorem contact_cases (d e : Dart (G := G) marks) (same : near d = near e) :
    d = e ∨ other rotation P d = e := by
  obtain ⟨k,bound,eq⟩ := FacialStarCompletion.covers rotation sphere.cyclic d.val.symm
    e.val.symm same.symm
  change k < G.degree (near d) at bound
  rw [near_six rotation P d] at bound
  have atP := (P.opposite d.val d.property ⟨k,bound⟩).mp (by
    change marks (((spin ^ k) d.val.symm).snd)
    rw [eq]
    exact e.property)
  rcases atP with zero | three
  · have index : k = 0 := congrArg Fin.val zero
    rw [index,pow_zero] at eq
    exact Or.inl (Subtype.ext (congrArg SimpleGraph.Dart.symm eq))
  · have index : k = 3 := congrArg Fin.val three
    rw [index] at eq
    exact Or.inr (Subtype.ext (congrArg SimpleGraph.Dart.symm eq))

end
end FourColor.MidpointSubdivision
