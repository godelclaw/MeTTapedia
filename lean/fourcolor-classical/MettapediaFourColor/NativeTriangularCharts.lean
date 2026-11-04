import MettapediaFourColor.EulerianDartGeometry
import MettapediaFourColor.TriangularRefinementLabels
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder

/-!
# Oriented triangular charts read from an actual spherical map

Every cell is an actual facial orbit. Its three side positions follow the
original face permutation, so chart choices rotate a triangle and never
reflect it. The resulting coordinates retain all original darts.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceCyclicOrder
open EulerianSphere EulerianDartGeometry Equiv Equiv.Perm

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)

def side (f : OrbitFace R) (i : Fin 3) : R.D := (R.phi ^ i.val) (root f)

include root_face

theorem side_face (f : OrbitFace R) (i : Fin 3) :
    dartOrbitFace R (side R root f i) = f := by
  apply Eq.trans _ (root_face f)
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl R.phi (root f)).pow_left

include geometry

theorem root_card (f : OrbitFace R) : (R.faceOrbit (root f)).card = 3 := by
  rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit, root_face]
  exact geometry.triangles f

theorem side_injective (f : OrbitFace R) : Function.Injective (side R root f) := by
  intro i j same
  have cycle := phi_isCycleOn_faceOrbit R (root f)
  have eq := (cycle.pow_apply_eq_pow_apply (R.mem_faceOrbit_self (root f))).mp same
  change i.val % (R.faceOrbit (root f)).card = j.val % (R.faceOrbit (root f)).card at eq
  rw [root_card R geometry root root_face f, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at eq
  exact Fin.ext eq

theorem side_rotate (f : OrbitFace R) (i : Fin 3) :
    side R root f (i + 1) = R.phi (side R root f i) := by
  have cube := triangular R geometry (root f)
  fin_cases i
  · rfl
  · rfl
  · exact cube.symm

def read : OrbitFace R × Fin 3 → R.D := fun q => side R root q.1 q.2

theorem read_bijective : Function.Bijective (read R root) := by
  constructor
  · rintro ⟨f, i⟩ ⟨g, j⟩ same
    have faces := congrArg (dartOrbitFace R) same
    change dartOrbitFace R (side R root f i) = dartOrbitFace R (side R root g j) at faces
    rw [side_face R root root_face, side_face R root root_face] at faces
    subst g
    exact congrArg (Prod.mk f) (side_injective R geometry root root_face f same)
  · intro d
    let f := dartOrbitFace R d
    have member : d ∈ R.faceOrbit (root f) := by
      rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit, root_face]
      exact (mem_orbitFaceDarts_iff R f d).mpr rfl
    obtain ⟨i, _, eq⟩ := (phi_isCycleOn_faceOrbit R (root f)).exists_pow_eq
      (R.mem_faceOrbit_self (root f)) member
    refine ⟨(f, ⟨i, ?_⟩), eq⟩
    simpa only [root_card R geometry root root_face f] using ‹i < (R.faceOrbit (root f)).card›

def chart : OrbitFace R × Fin 3 ≃ R.D :=
  Equiv.ofBijective (read R root) (read_bijective R geometry root root_face)

@[simp] theorem chart_apply (q : OrbitFace R × Fin 3) :
    chart R geometry root root_face q = side R root q.1 q.2 := rfl

theorem chart_face (q : OrbitFace R × Fin 3) :
    dartOrbitFace R (chart R geometry root root_face q) = q.1 :=
  side_face R root root_face q.1 q.2

theorem chart_rotate (q : OrbitFace R × Fin 3) :
    chart R geometry root root_face (q.1, q.2 + 1) =
      R.phi (chart R geometry root root_face q) :=
  side_rotate R geometry root root_face q.1 q.2

end
end FourColor.NativeTriangularCharts
