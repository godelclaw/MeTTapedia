import MettapediaFourColor.NativeFourSideFaces
import MettapediaFourColor.TriangularDiskDoubleColouring

/-!
# The complete simple outer boundary of a four-edge facial shore

The opposite retained darts are exactly one four-sided outer face. Their
original vertex labels are distinct, and every other face is triangular.
These are supplied boundary facts, not assumptions that a cut was a disk.
Connectedness, Euler equality and minimum degree complete disk admission.
-/
namespace FourColor.NativeFourSideBoundary

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation NativeFourSideFaces

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)
  (cut : Finset E) (separates : Cut R side cut)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R) (four : cut.card = 4)
  (root : Dart R side) (outside : ¬ side (dartOrbitFace R root.val))

local notation "f" => facial R side
local notation "O" => opposite R side
local notation "S" => rotation R side root

include geometry outside in
theorem member_power (n : ℕ) : ((f)^n) root ∈ O := by
  induction n with
  | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      opposite_forward R side geometry _ (Finset.mem_filter.mp ih).2⟩

include separates geometry simple four outside in
theorem face_darts : orbitFaceDarts (S) (dartOrbitFace (S) root) = O := by
  ext y
  rw [mem_orbitFaceDarts_iff]
  constructor
  · intro same
    have cycle : (f).SameCycle root y := (Quotient.exact same).symm
    obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
    exact member_power R side geometry root outside n
  · intro member
    obtain ⟨i,rfl⟩ := (orbit R side cut separates geometry simple four root outside).2 y member
    exact Quotient.sound (Equiv.Perm.SameCycle.symm
      (show (f).SameCycle root (((f)^i.val) root) from ⟨(i.val : ℤ),by simp⟩))

include separates geometry simple four outside in
theorem outer_card : (orbitFaceDarts (S) (TriangularDiskDouble.outer (S))).card = 4 := by
  change (orbitFaceDarts (S) (dartOrbitFace (S) root)).card = 4
  rw [face_darts R side cut separates geometry simple four root outside,
    opposite_card R side cut separates,four]

include geometry simple in
theorem source_two_ne (x : Dart R side) (hx : x ∈ O) :
    R.vertOf ((f) ((f) x)).val ≠ R.vertOf x.val := by
  intro same
  have reverse : ((f) x).val = R.alpha x.val := by
    apply simple
    · exact source_step R side x
    · have target := (source_step R side ((f) x)).symm.trans same
      simpa only [R.alpha_involutive] using target
  have absent := (Finset.mem_filter.mp hx).2
  have selected := x.property.resolve_left absent
  exact opposite_forward R side geometry x absent (reverse.symm ▸ selected)

include separates geometry simple four in
theorem vertices_injective (a b : Dart R side) (ha : a ∈ O) (hb : b ∈ O)
    (same : R.vertOf a.val = R.vertOf b.val) : a = b := by
  have absent := (Finset.mem_filter.mp ha).2
  obtain ⟨i,value⟩ := (orbit R side cut separates geometry simple four a absent).2 b hb
  rw [← value] at same ⊢
  fin_cases i
  · rfl
  · have edge := R.no_self_loops a.val
    have step := source_step R side a
    exact (edge (same.trans step)).elim
  · have bad := source_two_ne R side geometry simple a ha
    exact (bad (by
      simpa only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply] using same.symm)).elim
  · have returned := period R side cut separates geometry simple four a absent
    have loop := R.no_self_loops ((f) ((f) ((f) a))).val
    have step := source_step R side ((f) ((f) ((f) a)))
    have first : R.vertOf ((f) ((f) ((f) a))).val = R.vertOf a.val := by
      simpa only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply] using same.symm
    exact (loop (first.trans ((congrArg (fun y : Dart R side => R.vertOf y.val)
      returned).symm.trans step))).elim

include separates geometry simple four outside in
theorem outer_simple : Function.Injective
    (fun d : TriangularDiskDouble.OuterDart (S) => (S).vertOf d.val) := by
  intro a b same
  have member (d : TriangularDiskDouble.OuterDart (S)) : d.val ∈ O := by
    rw [← face_darts R side cut separates geometry simple four root outside,
      mem_orbitFaceDarts_iff]
    exact d.property
  apply Subtype.ext
  exact vertices_injective R side cut separates geometry simple four
    a.val b.val (member a) (member b) (congrArg Subtype.val same)

include separates geometry simple four outside in
theorem inner_triangles (face : OrbitFace (S))
    (different : face ≠ TriangularDiskDouble.outer (S)) :
    (orbitFaceDarts (S) face).card = 3 := by
  obtain ⟨y,rfl⟩ := exists_dartOrbitFace_eq (S) face
  have selected : side (dartOrbitFace R y.val) := by
    by_contra absent
    have member : y ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩
    rw [← face_darts R side cut separates geometry simple four root outside,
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
end FourColor.NativeFourSideBoundary
