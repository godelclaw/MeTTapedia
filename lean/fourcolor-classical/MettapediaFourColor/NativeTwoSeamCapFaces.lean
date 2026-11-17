import MettapediaFourColor.NativeTwoSeamFaces

/-!
# The capped shore has precisely one digon and original triangles

Exactly one orientation of each seam edge lies on the discarded face side.
Those two darts make the cap digon. All other retained facial cycles are
the original triangles. The count uses the literal edge carrier.
-/
namespace FourColor.NativeTwoSeamCapFaces

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCycleSpace EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side)

local notation "s" => NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side

def opposite : Finset (NativeInducedShore.Dart R s) :=
  Finset.univ.filter (fun x => ¬ side (dartOrbitFace R x.val))

include repeated in
theorem cut_kept (x : R.D) (member : R.edgeOf x ∈ NativeRepeatedCoreSplit.cut R d) :
    NativeInducedShore.keep R s x := by
  have source := NativeRepeatedCoreSplit.endpoints R d repeated x member
  have target := NativeRepeatedCoreSplit.endpoints R d repeated (R.alpha x)
    (by simpa only [R.edge_alpha] using member)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl source⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl target⟩⟩

include geometry four repeated separates in
theorem opposite_card : (opposite R d side).card = 2 := by
  have count : (opposite R d side).card = (NativeRepeatedCoreSplit.cut R d).card := by
    apply Finset.card_bij (fun x _ => R.edgeOf x.val)
    · intro x member
      exact NativeTwoSeamFaces.opposite_is_seam R d geometry four repeated side separates x
        ((Finset.mem_filter.mp member).2)
    · intro a ha b hb same
      have af := (Finset.mem_filter.mp ha).2
      have bf := (Finset.mem_filter.mp hb).2
      rcases R.edge_fiber_two_cases rfl same with equal | reverse
      · exact Subtype.ext equal
      · have edge := NativeTwoSeamFaces.opposite_is_seam R d geometry four repeated side
          separates b bf
        rcases (separates b.val).mp edge with forward | backward
        · exact (bf forward.1).elim
        · exact (af (reverse ▸ backward.1)).elim
    · intro e member
      let x := chosenDart R e
      have label : R.edgeOf x = e := chosenDart_edgeOf R e
      have edge : R.edgeOf x ∈ NativeRepeatedCoreSplit.cut R d := label ▸ member
      rcases (separates x).mp edge with forward | backward
      · let y : NativeInducedShore.Dart R s := ⟨R.alpha x,
          cut_kept R d repeated side _ (by simpa only [R.edge_alpha] using edge)⟩
        exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward.2⟩,
          (R.edge_alpha x).trans label⟩
      · let y : NativeInducedShore.Dart R s := ⟨x,cut_kept R d repeated side x edge⟩
        exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,backward.2⟩,label⟩
  exact count.trans (NativeRepeatedCoreSplit.cut_width R d geometry four)

local notation "f" => NativeTwoSeamFaces.facial R d side

theorem side_forward (x : NativeInducedShore.Dart R s)
    (inside : side (dartOrbitFace R x.val)) : side (dartOrbitFace R ((f) x).val) := by
  rw [NativeTwoSeamFaces.facial_step R d side x inside]
  simpa only [dartOrbitFace_phi_eq] using inside

theorem true_power (x : NativeInducedShore.Dart R s)
    (inside : side (dartOrbitFace R x.val)) (n : ℕ) :
    (((f) ^ n) x).val = (R.phi ^ n) x.val ∧
      side (dartOrbitFace R (((f) ^ n) x).val) := by
  induction n with
  | zero => exact ⟨rfl,inside⟩
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    have step := NativeTwoSeamFaces.facial_step R d side (((f) ^ n) x) ih.2
    refine ⟨?_,side_forward R d side _ ih.2⟩
    exact (congrArg Subtype.val step).trans (by
      change R.phi (((f) ^ n) x).val = (R.phi ^ (n+1)) x.val
      rw [ih.1,pow_succ',Perm.mul_apply])

include geometry in
theorem true_period (x : NativeInducedShore.Dart R s)
    (inside : side (dartOrbitFace R x.val)) : (f) ((f) ((f) x)) = x := by
  apply Subtype.ext
  have step := (true_power R d side x inside 3).1
  change ((f) ((f) ((f) x))).val = x.val
  exact step.trans (by simpa [pow_succ] using EulerianDartGeometry.triangular R geometry x.val)

include geometry in
theorem opposite_forward (x : NativeInducedShore.Dart R s)
    (outside : ¬ side (dartOrbitFace R x.val)) :
    ¬ side (dartOrbitFace R ((f) x).val) := by
  intro inside
  have period := true_period R d geometry side ((f) x) inside
  have back : (f) ((f) ((f) x)) = x := (f).injective period
  have trueAgain := side_forward R d side _ (side_forward R d side _ inside)
  exact outside (back ▸ trueAgain)

theorem face_ne (x : NativeInducedShore.Dart R s) : (f) x ≠ x := by
  intro equal
  let across : NativeInducedShore.Dart R s := ⟨R.alpha x.val,
    NativeInducedShore.closed R s x.val x.property⟩
  have step : R.vertOf ((f) x).val = R.vertOf (R.alpha x.val) :=
    congrArg Subtype.val (EulerianDartDeletion.vertex_next R (NativeInducedShore.keep R s) across)
  have same := congrArg (fun y : NativeInducedShore.Dart R s => R.vertOf y.val) equal
  exact R.no_self_loops x.val (same.symm.trans step)

include geometry four repeated separates in
theorem opposite_period (x : NativeInducedShore.Dart R s)
    (outside : ¬ side (dartOrbitFace R x.val)) : (f) ((f) x) = x := by
  have first : x ∈ opposite R d side := Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  have second : (f) x ∈ opposite R d side := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,opposite_forward R d geometry side x outside⟩
  have same : ({x,(f) x} : Finset (NativeInducedShore.Dart R s)) = opposite R d side := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset first (Finset.singleton_subset_iff.mpr second)
    · rw [opposite_card R d geometry four repeated side separates,
        Finset.card_pair (face_ne R d side x).symm]
  have third : (f) ((f) x) ∈ opposite R d side := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,opposite_forward R d geometry side _
      (opposite_forward R d geometry side x outside)⟩
  rw [← same,Finset.mem_insert,Finset.mem_singleton] at third
  exact third.resolve_right (fun equal => face_ne R d side x ((f).injective equal))

include geometry four repeated separates in
theorem two_or_three (x : NativeInducedShore.Dart R s) :
    (f) ((f) x) = x ∨ (f) ((f) ((f) x)) = x := by
  by_cases inside : side (dartOrbitFace R x.val)
  · exact Or.inr (true_period R d geometry side x inside)
  · exact Or.inl (opposite_period R d geometry four repeated side separates x inside)

end
end FourColor.NativeTwoSeamCapFaces
