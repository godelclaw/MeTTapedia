import MettapediaFourColor.TriangularRefinementCorridorSites
import MettapediaFourColor.HexagonalParityTransport

/-!
# Parity transport between the actual ends of a coarse edge

The interior junctions and ports cancel as vertices of the native map.
Only the two original corner vertices change parity, for every corridor
length. No equality of coordinate readings is substituted for vertex
identity in this argument.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceDualConnectedness HexagonalParityTransport
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} (m : ℕ) [NeZero m]

def corridorPort (c : C) (i : Fin (m+1)) : OrbitFace (TriangularRefinement.map (k := 3*m) A) :=
  if h : i.val < m then
    dartOrbitFace (TriangularRefinement.map (k := 3*m) A)
      (c,(up (3*m) (3*i.val) 0 (by omega),0))
  else dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corner (c,1))

def corridorJoint (c : C) (i : Fin m) : OrbitFace (TriangularRefinement.map (k := 3*m) A) :=
  dartOrbitFace (TriangularRefinement.map (k := 3*m) A)
    (c,(down (3*m) (3*i.val) 0 (by have := i.isLt; omega),1))

theorem port_castSucc (c : C) (i : Fin m) :
    corridorPort (A := A) m c i.castSucc =
      dartOrbitFace (TriangularRefinement.map (k := 3*m) A)
        (c,(up (3*m) (3*i.val) 0 (by have := i.isLt; omega),0)) := by
  simp [corridorPort,i.isLt]

theorem port_succ (c : C) (i : Fin m) :
    corridorPort (A := A) m c i.succ =
      dartOrbitFace (TriangularRefinement.map (k := 3*m) A)
        (c,(up (3*m) (3*i.val+2) 0 (by have := i.isLt; omega),1)) := by
  have bound := i.isLt
  by_cases h : i.val+1 < m
  · simp only [corridorPort,Fin.val_succ,h,dite_true]
    have link := next_port (k := 3*m) A c (3*i.val) (by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using link.symm
  · have last : i.val+1 = m := by omega
    have value : 3*m-1 = 3*i.val+2 := by omega
    simp [corridorPort,h,corner,boundaryDart_one,reverse,value]

theorem port_first (c : C) :
    corridorPort (A := A) m c 0 =
      dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corner (c,0)) := by
  have positive := NeZero.pos m
  simp [corridorPort,positive,corner,boundaryDart_zero]

theorem port_last (c : C) :
    corridorPort (A := A) m c (Fin.last m) =
      dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corner (c,1)) := by
  simp [corridorPort]

variable (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := 3*m) A))
  (L : Labels (V := V) A) (c : C)
  (distinct : Function.Injective (fun s => L.vertex (c,s)))
  (edgeDistinct : ∀ s : Fin 3, Function.Injective (edgeCorners L c s))

theorem actual_neighbour (d : TriangularRefinement.Dart C (3*m)) (r : Fin 6) :
    FanHoleStar.neighbour (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) d r =
      targetFace A d r.val := by
  change dartOrbitFace _ ((TriangularRefinement.map (k := 3*m) A).alpha
    (((TriangularRefinement.map (k := 3*m) A).phi ^ r.val) d)) = _
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  rfl

theorem corridor_next (i : Fin m) (b : Bool) :
    nextEndpoint _ (corridorSite L c m two distinct edgeDistinct i b) =
      corridorPort (A := A) m c (if b then i.succ else i.castSucc) := by
  have bound := i.isLt
  cases b
  · change FanHoleStar.neighbour
      (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) (corridorDart m c i false) (1 : Fin 6) = _
    rw [actual_neighbour]
    simp only [Bool.false_eq_true,ite_false]
    rw [port_castSucc]
    exact first_next A c (3*i.val) (by omega)
  · change FanHoleStar.neighbour
      (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) (corridorDart m c i true) (1 : Fin 6) = _
    rw [actual_neighbour]
    simp only [ite_true]
    rw [port_succ]
    exact second_next A c (3*i.val) (by omega)

theorem corridor_previous (i : Fin m) (b : Bool) :
    previousEndpoint _ (corridorSite L c m two distinct edgeDistinct i b) =
      corridorJoint (A := A) m c i := by
  have bound := i.isLt
  cases b
  · change FanHoleStar.neighbour
      (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) (corridorDart m c i false) (5 : Fin 6) = _
    rw [actual_neighbour]
    exact first_previous A c (3*i.val) (by omega)
  · change FanHoleStar.neighbour
      (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) (corridorDart m c i true) (5 : Fin 6) = _
    rw [actual_neighbour]
    exact second_previous A c (3*i.val) (by omega)

theorem corridor_endpoint_parity
    (v : OrbitFace (TriangularRefinement.map (k := 3*m) A)) :
    (∑ p : Fin m × Bool, (corridorSite L c m two distinct edgeDistinct p.1 p.2).contribution v) % 2 =
      (indicator (dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corner (c,0))) v +
        indicator (dartOrbitFace (TriangularRefinement.map (k := 3*m) A) (corner (c,1))) v) % 2 := by
  have transport := total_parity_forward _
    (fun p : Fin m × Bool => corridorSite L c m two distinct edgeDistinct p.1 p.2)
    (corridorPort (A := A) m c) (corridorJoint (A := A) m c) (fun _ => rfl)
    (corridor_next m two L c distinct edgeDistinct)
    (corridor_previous m two L c distinct edgeDistinct) v
  simpa only [port_first,port_last] using transport

end
end FourColor.TriangularRefinementCoordinates
