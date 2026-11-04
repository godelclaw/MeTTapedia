import MettapediaFourColor.TriangularRefinementCoordinates
import Mettapedia.GraphTheory.FourColor.GoertzelV24FaceOrbitIncidence

/-!
# Faithful vertex readings across refinement seams

Coarse corner labels obey the actual edge mate. Their barycentric weights
then descend to fine facial orbits. Equality of actual fine vertices forces
equality of all coarse-vertex weights, including across different cells.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence Equiv Equiv.Perm

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} (A : TriangularRefinement.Coarse C)

/-- The two endpoint labels reverse when crossing a coarse side. -/
structure Labels where
  vertex : C × Fin 3 → V
  mate_start : ∀ q, vertex (A.mate q) = vertex (q.1,q.2+1)

variable {A}

theorem Labels.mate_end (L : Labels (V := V) A) (q : C × Fin 3) :
    L.vertex ((A.mate q).1,(A.mate q).2+1) = L.vertex q := by
  have same := L.mate_start (A.mate q)
  rw [A.involutive] at same
  exact same.symm

variable [DecidableEq V]

def reading (L : Labels (V := V) A) {k : ℕ} (d : TriangularRefinement.Dart C k) (v : V) : ℕ :=
  localReading (fun s => L.vertex (d.1,s)) d.2 v

variable [Fintype C] [DecidableEq C] {k : ℕ} [NeZero k]

theorem reading_phi (L : Labels (V := V) A) (d : TriangularRefinement.Dart C k) (v : V) :
    reading L ((TriangularRefinement.map (k := k) A).phi d) v = reading L d v := by
  rcases d with ⟨c,d⟩
  by_cases boundary : Boundary d
  · rw [← boundaryDart_segment d boundary,phi_boundary]
    change localReading _ (turn (boundaryDart _ _)) v = localReading _ (boundaryDart _ _) v
    rw [local_boundary_turn,local_boundary]
    have first := L.mate_start (c,d.2)
    have second := L.mate_end (c,d.2)
    simp only [Prod.eta] at first second
    rw [first,second]
    have bound := (segment d).isLt
    have e1 : k - ((reverse (segment d)).val+1) = (segment d).val := by
      simp only [reverse]
      omega
    have e2 : (reverse (segment d)).val+1 = k-(segment d).val := by
      simp only [reverse]
      omega
    rw [e1,e2,Nat.add_comm]
  · rw [RotationSystem.phi_apply,TriangularRefinement.map_alpha,
      TriangularRefinement.flip_interior A c d boundary]
    change localReading (fun s => L.vertex (c,s)) (turn (TriangularCellSubdivision.flip d)) v =
      localReading (fun s => L.vertex (c,s)) d v
    unfold localReading
    rw [point_turn_flip d boundary]

theorem reading_sameCycle (L : Labels (V := V) A) {a b : TriangularRefinement.Dart C k}
    (same : (TriangularRefinement.map (k := k) A).phi.SameCycle a b) : reading L a = reading L b := by
  obtain ⟨n,_bound,eq⟩ := same.exists_pow_eq'
  have iter (n : ℕ) : reading L (((TriangularRefinement.map (k := k) A).phi ^ n) a) = reading L a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ',Perm.mul_apply]
      funext v
      rw [reading_phi]
      exact congrFun ih v
  rw [← eq]
  exact (iter n).symm

/-- An actual fine vertex has one globally defined vector of coarse weights. -/
def faceReading (L : Labels (V := V) A) :
    OrbitFace (TriangularRefinement.map (k := k) A) → V → ℕ :=
  Quotient.lift (reading L) (fun _ _ same => reading_sameCycle L same)

@[simp] theorem face_readback (L : Labels (V := V) A) (d : TriangularRefinement.Dart C k) :
    faceReading L (dartOrbitFace (TriangularRefinement.map (k := k) A) d) = reading L d := rfl

theorem equal_vertices_equal_readings (L : Labels (V := V) A) (a b : TriangularRefinement.Dart C k)
    (same : dartOrbitFace (TriangularRefinement.map (k := k) A) a =
      dartOrbitFace (TriangularRefinement.map (k := k) A) b) : reading L a = reading L b :=
  congrArg (faceReading L) same

end
end FourColor.TriangularRefinementCoordinates
