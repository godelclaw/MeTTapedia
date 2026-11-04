import MettapediaFourColor.TriangularRefinementCorridorCentres

/-!
# Joint independence within a refined corridor

The two types of centre use different residue classes of the barycentric
coordinates. The edge bound rules out adjacency between them, including
between consecutive cells. The proof works in the actual spherical dual.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C}

theorem singleton_potential {k : ℕ} [NeZero k] (L : Labels (V := V) A)
    (a : V) (v : OrbitFace (TriangularRefinement.map (k := k) A)) :
    potential L (fun u => decide (u = a)) v = faceReading L v a := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (TriangularRefinement.map (k := k) A) v
  simp [potential,face_readback,reading,Labels.map,localReading,weight]

variable (m : ℕ) [NeZero m] (L : Labels (V := V) A) (c : C)
  (distinct : Function.Injective (fun s => L.vertex (c,s)))

include distinct

theorem centre_first_weight (i : Fin m) (b : Bool) :
    faceReading L (corridorCentre (A := A) m c i b) (L.vertex (c,0)) =
      if b then 3*m-(3*i.val+2) else 3*m-3*i.val-1 := by
  rw [corridor_centre_reading]
  cases b <;> simp [weight,distinct.eq_iff]

theorem centre_second_weight (i : Fin m) (b : Bool) :
    faceReading L (corridorCentre (A := A) m c i b) (L.vertex (c,1)) =
      if b then 3*i.val+2 else 3*i.val := by
  rw [corridor_centre_reading]
  cases b <;> simp [weight,distinct.eq_iff]

theorem centre_third_weight (i : Fin m) (b : Bool) :
    faceReading L (corridorCentre (A := A) m c i b) (L.vertex (c,2)) =
      if b then 0 else 1 := by
  rw [corridor_centre_reading]
  cases b <;> simp [weight,distinct.eq_iff]

theorem corridor_centres_injective :
    Function.Injective (fun p : Fin m × Bool => corridorCentre (A := A) m c p.1 p.2) := by
  rintro ⟨i,b⟩ ⟨j,e⟩ same
  have second := congrArg (fun v => faceReading L v (L.vertex (c,1))) same
  have third := congrArg (fun v => faceReading L v (L.vertex (c,2))) same
  rw [centre_second_weight m L c distinct,centre_second_weight m L c distinct] at second
  rw [centre_third_weight m L c distinct,centre_third_weight m L c distinct] at third
  cases b <;> cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at second third
  all_goals try omega
  all_goals have sameIndex : i = j := Fin.ext (by omega)
  all_goals subst j
  all_goals rfl

theorem corridor_centres_independent
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3*m) A)) (i j : Fin m) (b e : Bool) :
    ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := 3*m) A) two)).Adj
        (corridorCentre (A := A) m c i b) (corridorCentre (A := A) m c j e) := by
  intro adjacent
  have first := potential_adjacent_bound L (fun v => decide (v = L.vertex (c,0))) two adjacent
  have second := potential_adjacent_bound L (fun v => decide (v = L.vertex (c,1))) two adjacent
  simp_rw [singleton_potential,centre_first_weight m L c distinct] at first
  simp_rw [singleton_potential,centre_second_weight m L c distinct] at second
  have ib := i.isLt
  have jb := j.isLt
  cases b <;> cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at first second
  all_goals try omega
  all_goals have same : i = j := Fin.ext (by omega)
  all_goals subst j
  all_goals exact SimpleGraph.irrefl _ adjacent

end
end FourColor.TriangularRefinementCoordinates
