import MettapediaFourColor.TriangularRefinementLabels
import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths

/-!
# Actual endpoints of a two-hole corridor cell

The two root darts share one actual junction face. The remaining endpoints
are three edge segments apart. These are facial-orbit equalities, stronger
than equality of coordinate readings.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence GoertzelV24HexFaceRungType

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type} [Fintype C] [DecidableEq C]
  (A : TriangularRefinement.Coarse C) {k : ℕ} [NeZero k]

def targetFace (d : TriangularRefinement.Dart C k) (r : ℕ) :=
  dartOrbitFace (TriangularRefinement.map (k := k) A)
    ((TriangularRefinement.map (k := k) A).rho
      (((TriangularRefinement.map (k := k) A).phi ^ r) d))

theorem down_period (c : C) (i j : ℕ) (h : i+j+1 < k) (s : Fin 3) :
    ((TriangularRefinement.map (k := k) A).phi ^ 6) (c,(down k i j h,s)) =
      (c,(down k i j h,s)) := by
  have cycle := faceOrbit_isCycleOn (TriangularRefinement.map (k := k) A)
    (c,(down k i j h,s))
  have eq := cycle.pow_card_apply ((TriangularRefinement.map (k := k) A).mem_faceOrbit_self
    (c,(down k i j h,s)))
  rwa [TriangularRefinementFaceLengths.down_six] at eq

theorem predecessor_of_period {d e : TriangularRefinement.Dart C k}
    (period : ((TriangularRefinement.map (k := k) A).phi ^ 6) d = d)
    (step : (TriangularRefinement.map (k := k) A).phi e = d) :
    ((TriangularRefinement.map (k := k) A).phi ^ 5) d = e := by
  apply (TriangularRefinement.map (k := k) A).phi.injective
  rw [← Equiv.Perm.mul_apply,← pow_succ',step]
  exact period

theorem first_next (c : C) (i : ℕ) (h : i+1 < k) :
    targetFace A (c,(down k i 0 (by omega),2)) 1 =
      dartOrbitFace (TriangularRefinement.map (k := k) A) (c,(up k i 0 (by omega),0)) := by
  unfold targetFace
  rw [pow_one,phi_down_two]
  rfl

theorem first_previous (c : C) (i : ℕ) (h : i+1 < k) :
    targetFace A (c,(down k i 0 (by omega),2)) 5 =
      dartOrbitFace (TriangularRefinement.map (k := k) A) (c,(down k i 0 (by omega),1)) := by
  have before : (TriangularRefinement.map (k := k) A).phi
      (c,(up k i 1 (by omega),0)) = (c,(down k i 0 (by omega),2)) :=
    phi_up_zero A c i 1 (by omega) (by omega)
  unfold targetFace
  rw [predecessor_of_period A (down_period A c i 0 _ 2) before]
  change dartOrbitFace (TriangularRefinement.map (k := k) A)
    (c,(up k i 1 (by omega),1)) = _
  rw [← phi_down_one A c i 0 (by omega),dartOrbitFace_phi_eq]

theorem second_next (c : C) (i : ℕ) (h : i+2 < k) :
    targetFace A (c,(down k (i+1) 0 (by omega),0)) 1 =
      dartOrbitFace (TriangularRefinement.map (k := k) A)
        (c,(up k (i+2) 0 (by omega),1)) := by
  unfold targetFace
  rw [pow_one,phi_down_zero]
  rfl

theorem second_previous (c : C) (i : ℕ) (h : i+2 < k) :
    targetFace A (c,(down k (i+1) 0 (by omega),0)) 5 =
      dartOrbitFace (TriangularRefinement.map (k := k) A) (c,(down k i 0 (by omega),1)) := by
  have before : (TriangularRefinement.map (k := k) A).phi
      (c,(up k (i+1) 0 (by omega),1)) = (c,(down k (i+1) 0 (by omega),0)) :=
    phi_up_one A c (i+1) 0 (by omega) (by omega)
  unfold targetFace
  rw [predecessor_of_period A (down_period A c (i+1) 0 _ 0) before]
  change dartOrbitFace (TriangularRefinement.map (k := k) A)
    (c,(up k (i+1) 0 (by omega),2)) = _
  have across := phi_up_two (k := k) A c (i+1) 0 (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at across
  rw [← across,dartOrbitFace_phi_eq]

/-- Consecutive cells share the same actual port, not merely the same
barycentric labels. -/
theorem next_port (c : C) (i : ℕ) (h : i+3 < k) :
    dartOrbitFace (TriangularRefinement.map (k := k) A)
      (c,(up k (i+2) 0 (by omega),1)) =
    dartOrbitFace (TriangularRefinement.map (k := k) A)
      (c,(up k (i+3) 0 (by omega),0)) := by
  have first := dartOrbitFace_phi_eq (TriangularRefinement.map (k := k) A)
    (c,(up k (i+2) 0 (by omega),1))
  rw [phi_up_one A c (i+2) 0 _ (by omega)] at first
  have second := dartOrbitFace_phi_eq (TriangularRefinement.map (k := k) A)
    (c,(down k (i+2) 0 (by omega),0))
  rw [phi_down_zero] at second
  exact first.symm.trans second.symm

end
end FourColor.TriangularRefinementCoordinates
