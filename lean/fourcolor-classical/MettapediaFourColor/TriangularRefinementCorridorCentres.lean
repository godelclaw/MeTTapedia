import MettapediaFourColor.TriangularRefinementSeparation

/-!
# Geometric centres of parity corridors

Each matched coarse edge carries two centres per three refinement steps.
Most of their barycentric mass is on the two endpoints of that edge.
Centres on a disjoint coarse edge carry at most one unit of that mass.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} (m : ℕ) [NeZero m]

def corridorDart (c : C) (j : Fin m) (second : Bool) :
    TriangularRefinement.Dart C (3*m) :=
  if second then (c,(down (3*m) (3*j.val+1) 0 (by have := j.isLt; omega),0))
  else (c,(down (3*m) (3*j.val) 0 (by have := j.isLt; omega),2))

def corridorCentre (c : C) (j : Fin m) (second : Bool) :
    OrbitFace (TriangularRefinement.map (k := 3*m) A) :=
  dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corridorDart m c j second)

theorem corridor_centre_reading (L : Labels (V := V) A) (c : C) (j : Fin m)
    (second : Bool) (v : V) :
    faceReading L (corridorCentre (A := A) m c j second) v =
      if second then
        (3*m-(3*j.val+2))*weight (L.vertex (c,0)) v +
          (3*j.val+2)*weight (L.vertex (c,1)) v
      else
        (3*m-3*j.val-1)*weight (L.vertex (c,0)) v +
          (3*j.val)*weight (L.vertex (c,1)) v + weight (L.vertex (c,2)) v := by
  cases second <;>
    simp [corridorCentre,corridorDart,face_readback,reading,localReading,point,down]

def edgeSelect (a b v : V) : Bool := decide (v = a ∨ v = b)

theorem own_edge_mass (L : Labels (V := V) A) (c : C)
    (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (j : Fin m) (second : Bool) :
    potential L (edgeSelect (L.vertex (c,0)) (L.vertex (c,1)))
      (corridorCentre (A := A) m c j second) = if second then 3*m else 3*m-1 := by
  unfold potential
  rw [corridor_centre_reading]
  have bound := j.isLt
  cases second <;> simp [Labels.map,weight,edgeSelect,distinct.eq_iff] <;> omega

theorem other_edge_mass (L : Labels (V := V) A) (c : C) (a b : V)
    (away : ∀ s : Fin 2, L.vertex (c,s.castSucc) ≠ a ∧ L.vertex (c,s.castSucc) ≠ b)
    (j : Fin m) (second : Bool) :
    potential L (edgeSelect a b) (corridorCentre (A := A) m c j second) ≤ 1 := by
  unfold potential
  rw [corridor_centre_reading]
  have zero := away 0
  have one := away 1
  change L.vertex (c,0) ≠ a ∧ L.vertex (c,0) ≠ b at zero
  change L.vertex (c,1) ≠ a ∧ L.vertex (c,1) ≠ b at one
  cases second <;> simp [Labels.map,weight,edgeSelect,zero,one]
  split_ifs <;> omega

theorem corridors_separated (L : Labels (V := V) A) (large : 2 ≤ m)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3*m) A))
    (c d : C) (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (disjoint : ∀ s : Fin 2,
      L.vertex (d,s.castSucc) ≠ L.vertex (c,0) ∧
        L.vertex (d,s.castSucc) ≠ L.vertex (c,1))
    (i j : Fin m) (b e : Bool) :
    corridorCentre (A := A) m c i b ≠ corridorCentre (A := A) m d j e ∧
      ¬ (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
        (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two)).Adj
          (corridorCentre (A := A) m c i b) (corridorCentre (A := A) m d j e) := by
  apply separated_of_potential_gap L (edgeSelect (L.vertex (c,0)) (L.vertex (c,1))) two
  have own := own_edge_mass m L c distinct i b
  have other := other_edge_mass m L d (L.vertex (c,0)) (L.vertex (c,1)) disjoint j e
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at own <;> omega

end
end FourColor.TriangularRefinementCoordinates
