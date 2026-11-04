import MettapediaFourColor.NativeCoarseTriangulation
import MettapediaFourColor.NativeCorridorFlanks

/-!
# Native link separation excludes a common coarse triangle

The geometric separation used to choose corridor flanks is read in the
original vertex rotation. These lemmas transport it to the actual coarse
face charts, including their ordered corner labels.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence EulerianSphere NativeCorridorFlanks

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)

theorem chart_corners_adjacent (f : OrbitFace rotation.toRotationSystem)
    (i j : Fin 3) (different : i ≠ j) :
    G.Adj ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,i))
      ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,j)) := by
  let R := rotation.toRotationSystem
  let geom := ofSimple rotation sphere
  have consecutive (s : Fin 3) :
      G.Adj ((labels R geom root root_face).vertex (f,s))
        ((labels R geom root root_face).vertex (f,s+1)) := by
    have target := side_target R geom root root_face f s
    change (side R root f s).snd = ((labels R geom root root_face).vertex (f,s+1)) at target
    exact target ▸ (side R root f s).adj
  have cases3 : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  rcases cases3 i j different with next | previous
  · rw [next]
    exact consecutive i
  · rw [previous]
    exact (consecutive j).symm

theorem consecutive_not_separated (f : OrbitFace rotation.toRotationSystem) (i : Fin 3) :
    ¬ Separated G rotation
      ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,i))
      ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,i+1))
      ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,i+2)) := by
  let R := rotation.toRotationSystem
  let geom := ofSimple rotation sphere
  let e := R.alpha (side R root f (i+2))
  have wrap : (i+2)+1 = i := by omega
  have source : e.fst = ((labels R geom root root_face).vertex (f,i)) := by
    change R.vertOf (R.alpha (side R root f (i+2))) = _
    rw [side_target R geom root root_face, wrap]
    rfl
  have rotated : (rotation.vertexRotation e).snd =
      ((labels R geom root root_face).vertex (f,i+1)) := by
    have next := side_rotate R geom root root_face f (i+2)
    rw [wrap] at next
    change side R root f i = R.rho e at next
    change R.vertOf (R.alpha (R.rho e)) = _
    rw [← next, side_target R geom root root_face]
    rfl
  intro apart
  exact apart.2 ⟨e, source, Or.inr ⟨rfl, rotated⟩⟩

theorem separated_no_common_face {v x y : V}
    (separated : Separated G rotation v x y) (vx : v ≠ x) (vy : v ≠ y) :
    ¬ ∃ f : OrbitFace rotation.toRotationSystem,
      (∃ a : Fin 3, ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,a)) = v) ∧
      (∃ b : Fin 3, ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,b)) = x) ∧
      (∃ c : Fin 3, ((labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face).vertex (f,c)) = y) := by
  rintro ⟨f, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have ab : a ≠ b := by rintro rfl; exact vx (ha.symm.trans hb)
  have ac : a ≠ c := by rintro rfl; exact vy (ha.symm.trans hc)
  have bc : b ≠ c := by rintro rfl; exact separated.1 (hb.symm.trans hc)
  have order : (b = a+1 ∧ c = a+2) ∨ (c = a+1 ∧ b = a+2) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have flipped : Separated G rotation v y x := by
    refine ⟨Ne.symm separated.1, ?_⟩
    rintro ⟨d, source, case⟩
    exact separated.2 ⟨d, source, case.symm⟩
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply consecutive_not_separated G rotation sphere root root_face f a
    rwa [ha,hb,hc]
  · apply consecutive_not_separated G rotation sphere root root_face f a
    rwa [ha,hc,hb]

end
end FourColor.NativeTriangularCharts
