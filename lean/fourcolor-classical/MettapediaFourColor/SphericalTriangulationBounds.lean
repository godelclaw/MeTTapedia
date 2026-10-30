import MettapediaFourColor.InducedSphericalRotation
import MettapediaFourColor.EulerianDartGeometry

/-!
# Facial lower bounds in simple spherical maps

Looplessness excludes one-dart faces. Simplicity and two distinct
neighbours exclude two-dart faces. Euler and exact edge accounting can
therefore recover triangularity after a separator cut.
-/

namespace FourColor.SphericalTriangulationBounds

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

def TwoNeighbours : Prop := ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b

theorem rotation_not_fixed (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (neighbours : TwoNeighbours G) (d : G.Dart) : rotation.vertexRotation d ≠ d := by
  intro fixed
  obtain ⟨a,b,ha,hb,different⟩ := neighbours d.fst
  let da : G.Dart := ⟨(d.fst,a),ha⟩
  let db : G.Dart := ⟨(d.fst,b),hb⟩
  have left := (cyclic d da rfl).eq_of_left fixed
  have right := (cyclic d db rfl).eq_of_left fixed
  exact different (congrArg (fun x : G.Dart => x.snd) (left.symm.trans right))

theorem face_not_two (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (neighbours : TwoNeighbours G) (d : G.Dart) :
    rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d) ≠ d := by
  let R := rotation.toRotationSystem
  intro returned
  have source : (R.phi d).fst = d.snd := R.vert_rho (R.alpha d)
  have target : (R.phi d).snd = d.fst := by
    have eq := congrArg R.vertOf returned
    change R.vertOf (R.rho (R.alpha (R.phi d))) = R.vertOf d at eq
    rwa [R.vert_rho] at eq
  have reversed : R.phi d = d.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  exact rotation_not_fixed G rotation cyclic neighbours d.symm reversed

theorem face_card_lower_of_no_two
    (noTwo : ∀ d, rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d) ≠ d)
    (f : OrbitFace rotation.toRotationSystem) :
    3 ≤ (orbitFaceDarts rotation.toRotationSystem f).card := by
  let R := rotation.toRotationSystem
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have first := EulerianDartGeometry.face_not_fixed R d
  have second := noTwo d
  have third : R.phi d ≠ R.phi (R.phi d) := fun eq => first (R.phi.injective eq).symm
  have subset : ({d,R.phi d,R.phi (R.phi d)} : Finset G.Dart) ⊆ R.faceOrbit d := by
    intro x member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with eq | eq | eq
    · exact eq ▸ R.mem_faceOrbit_self d
    · exact eq ▸ R.phi_mem_faceOrbit (R.mem_faceOrbit_self d)
    · exact eq ▸ R.phi_mem_faceOrbit (R.phi_mem_faceOrbit (R.mem_faceOrbit_self d))
  have cardinal : ({d,R.phi d,R.phi (R.phi d)} : Finset G.Dart).card = 3 := by
    exact Finset.card_triple_eq_three_iff.mpr ⟨first.symm,second.symm,third⟩
  rw [← cardinal]
  exact Finset.card_le_card subset

theorem face_card_lower (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (neighbours : TwoNeighbours G) (f : OrbitFace rotation.toRotationSystem) :
    3 ≤ (orbitFaceDarts rotation.toRotationSystem f).card :=
  face_card_lower_of_no_two G rotation (face_not_two G rotation cyclic neighbours) f

/-- A two-dart face in a connected simple map makes the whole graph a
single edge. Thus a connected map with at least three vertices has no
such face, even when it has leaves. -/
theorem face_not_two_of_connected
    (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (connected : G.Connected) (size : 3 ≤ Fintype.card V) (d : G.Dart) :
    rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d) ≠ d := by
  let R := rotation.toRotationSystem
  intro returned
  have source : (R.phi d).fst = d.snd := R.vert_rho (R.alpha d)
  have target : (R.phi d).snd = d.fst := by
    have eq := congrArg R.vertOf returned
    change R.vertOf (R.rho (R.alpha (R.phi d))) = R.vertOf d at eq
    rwa [R.vert_rho] at eq
  have reversed : R.phi d = d.symm :=
    SimpleGraph.Dart.ext _ _ (Prod.ext source target)
  have fixedRight : rotation.vertexRotation d.symm = d.symm := reversed
  have fixedLeft : rotation.vertexRotation d = d := by
    rw [reversed] at returned
    exact returned
  have onlyLeft (v : V) (edge : G.Adj d.fst v) : v = d.snd := by
    let e : G.Dart := ⟨(d.fst,v),edge⟩
    exact (congrArg (fun x : G.Dart => x.snd)
      ((cyclic d e rfl).eq_of_left fixedLeft)).symm
  have onlyRight (v : V) (edge : G.Adj d.snd v) : v = d.fst := by
    let e : G.Dart := ⟨(d.snd,v),edge⟩
    exact (congrArg (fun x : G.Dart => x.snd)
      ((cyclic d.symm e rfl).eq_of_left fixedRight)).symm
  have walkClosed {u v : V} (walk : G.Walk u v)
      (start : u = d.fst ∨ u = d.snd) : v = d.fst ∨ v = d.snd := by
    induction walk with
    | nil => exact start
    | @cons u v w edge rest ih =>
      apply ih
      rcases start with rfl | rfl
      · exact Or.inr (onlyLeft v edge)
      · exact Or.inl (onlyRight v edge)
  have subset : (Finset.univ : Finset V) ⊆ {d.fst,d.snd} := by
    intro v _
    obtain ⟨walk⟩ := connected d.fst v
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      walkClosed walk (Or.inl rfl)
  have count := Finset.card_le_card subset
  have pair : ({d.fst,d.snd} : Finset V).card = 2 := by simp [d.fst_ne_snd]
  rw [Finset.card_univ,pair] at count
  omega

theorem faces_le_darts_of_connected
    (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (connected : G.Connected) (size : 3 ≤ Fintype.card V) :
    3 * Fintype.card (OrbitFace rotation.toRotationSystem) ≤ Fintype.card G.Dart := by
  have bounds := Finset.sum_le_sum (s := Finset.univ)
    (fun f _ => face_card_lower_of_no_two G rotation
      (face_not_two_of_connected G rotation cyclic connected size) f)
  rw [sum_card_orbitFaceDarts_eq_card_darts] at bounds
  have native : 3 * Fintype.card (OrbitFace rotation.toRotationSystem) ≤
      Fintype.card rotation.toRotationSystem.D := by simpa [Nat.mul_comm] using bounds
  exact native.trans_eq (Fintype.card_congr (Equiv.refl _))

theorem faces_le_darts (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (neighbours : TwoNeighbours G) :
    3 * Fintype.card (OrbitFace rotation.toRotationSystem) ≤ Fintype.card G.Dart := by
  have bounds := Finset.sum_le_sum (s := Finset.univ)
    (fun f _ => face_card_lower G rotation cyclic neighbours f)
  rw [sum_card_orbitFaceDarts_eq_card_darts] at bounds
  have native : 3 * Fintype.card (OrbitFace rotation.toRotationSystem) ≤
      Fintype.card rotation.toRotationSystem.D := by simpa [Nat.mul_comm] using bounds
  exact native.trans_eq (Fintype.card_congr (Equiv.refl _))

theorem triangular_of_tight (cyclic : VertexRotationCyclic rotation.toRotationSystem)
    (neighbours : TwoNeighbours G)
    (tight : Fintype.card G.Dart = 3 * Fintype.card (OrbitFace rotation.toRotationSystem)) :
    ∀ f : OrbitFace rotation.toRotationSystem,
      (orbitFaceDarts rotation.toRotationSystem f).card = 3 := by
  have total : (∑ f : OrbitFace rotation.toRotationSystem, 3) =
      ∑ f : OrbitFace rotation.toRotationSystem, (orbitFaceDarts rotation.toRotationSystem f).card := by
    rw [sum_card_orbitFaceDarts_eq_card_darts]
    have darts : Fintype.card rotation.toRotationSystem.D = Fintype.card G.Dart :=
      Fintype.card_congr (Equiv.refl _)
    rw [darts,tight]
    simp [Nat.mul_comm]
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun f (_ : f ∈ (Finset.univ : Finset (OrbitFace rotation.toRotationSystem))) =>
      face_card_lower G rotation cyclic neighbours f)).mp total
  exact fun f => (each f (Finset.mem_univ f)).symm

end
end FourColor.SphericalTriangulationBounds
