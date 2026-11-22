import MettapediaFourColor.NativeFiveSideFaces
import MettapediaFourColor.NativeFourSideBoundary
import MettapediaFourColor.TriangularDiskDoubleColouring

/-!
# The complete simple outer boundary of a five-edge facial shore

The opposite retained darts are exactly one five-sided outer face. Their
original vertex labels are distinct, and every other face is triangular.
These are supplied boundary facts, not assumptions that a cut was a disk.
Connectedness, Euler equality and minimum degree complete disk admission.
-/
namespace FourColor.NativeFiveSideBoundary

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation NativeFiveSideFaces NativeFourSideFaces
open NativeFourSideBoundary (member_power source_two_ne)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)
  (cut : Finset E) (separates : Cut R side cut)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R) (five : cut.card = 5)
  (root : Dart R side) (outside : ¬ side (dartOrbitFace R root.val))

local notation "f" => facial R side
local notation "O" => opposite R side
local notation "S" => rotation R side root

include separates geometry simple five outside in
theorem face_darts : orbitFaceDarts (S) (dartOrbitFace (S) root) = O := by
  ext y
  rw [mem_orbitFaceDarts_iff]
  constructor
  · intro same
    have cycle : (f).SameCycle root y := (Quotient.exact same).symm
    obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
    exact member_power R side geometry root outside n
  · intro member
    obtain ⟨i,rfl⟩ := (orbit R side cut separates geometry simple five root outside).2 y member
    exact Quotient.sound (Equiv.Perm.SameCycle.symm
      (show (f).SameCycle root (((f)^i.val) root) from ⟨(i.val : ℤ),by simp⟩))

include separates geometry simple five outside in
theorem outer_card : (orbitFaceDarts (S) (TriangularDiskDouble.outer (S))).card = 5 := by
  change (orbitFaceDarts (S) (dartOrbitFace (S) root)).card = 5
  rw [face_darts R side cut separates geometry simple five root outside,
    opposite_card R side cut separates,five]

include separates geometry simple five in
theorem vertices_injective (a b : Dart R side) (ha : a ∈ O) (hb : b ∈ O)
    (same : R.vertOf a.val = R.vertOf b.val) : a = b := by
  have absent := (Finset.mem_filter.mp ha).2
  obtain ⟨i,value⟩ := (orbit R side cut separates geometry simple five a absent).2 b hb
  rw [← value] at same ⊢
  fin_cases i
  · rfl
  · have edge := R.no_self_loops a.val
    have step := source_step R side a
    exact (edge (same.trans step)).elim
  · have bad := source_two_ne R side geometry simple a ha
    exact (bad (by
      simpa only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply] using same.symm)).elim
  · have returned := period R side cut separates geometry simple five a absent
    have atThree : ((f)^3) a ∈ O :=
      NativeFourSideBoundary.member_power R side geometry a absent 3
    have bad := source_two_ne R side geometry simple (((f)^3) a) atThree
    apply False.elim (bad ?_)
    calc
      R.vertOf ((f) ((f) (((f)^3) a))).val = R.vertOf (((f)^5) a).val := by
        simp only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply]
      _ = R.vertOf a.val := congrArg (fun y : Dart R side => R.vertOf y.val) returned
      _ = R.vertOf (((f)^3) a).val := same
  · have returned := period R side cut separates geometry simple five a absent
    have closed : (f) (((f)^4) a) = a := by
      simpa only [pow_succ',Perm.mul_apply] using returned
    have loop := R.no_self_loops (((f)^4) a).val
    have step := source_step R side (((f)^4) a)
    rw [closed] at step
    exact (loop (same.symm.trans step)).elim

include separates geometry simple five outside in
theorem outer_simple : Function.Injective
    (fun d : TriangularDiskDouble.OuterDart (S) => (S).vertOf d.val) := by
  intro a b same
  have member (d : TriangularDiskDouble.OuterDart (S)) : d.val ∈ O := by
    rw [← face_darts R side cut separates geometry simple five root outside,
      mem_orbitFaceDarts_iff]
    exact d.property
  apply Subtype.ext
  exact vertices_injective R side cut separates geometry simple five
    a.val b.val (member a) (member b) (congrArg Subtype.val same)

include separates geometry simple five outside in
theorem inner_triangles (face : OrbitFace (S))
    (different : face ≠ TriangularDiskDouble.outer (S)) :
    (orbitFaceDarts (S) face).card = 3 := by
  obtain ⟨y,rfl⟩ := exists_dartOrbitFace_eq (S) face
  have selected : side (dartOrbitFace R y.val) := by
    by_contra absent
    have member : y ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩
    rw [← face_darts R side cut separates geometry simple five root outside,
      mem_orbitFaceDarts_iff] at member
    exact different member
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have cycle := GoertzelV24HexFaceRungType.faceOrbit_isCycleOn (S) y
  have period : ((S).phi^3) y = y := by
    change (f) ((f) ((f) y)) = y
    exact true_period R side geometry y selected
  have divides := (cycle.pow_apply_eq ((S).mem_faceOrbit_self y)).mp period
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · have fixed := cycle.pow_card_apply ((S).mem_faceOrbit_self y)
    rw [one,pow_one] at fixed
    exact (face_ne R side y fixed).elim
  · exact three

end
end FourColor.NativeFiveSideBoundary
