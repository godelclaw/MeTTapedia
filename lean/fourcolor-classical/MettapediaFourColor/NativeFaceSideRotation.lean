import MettapediaFourColor.NativeInducedShore

/-!
# A shore retaining exactly its facial side and cut occurrences

The actual dart carrier keeps an edge when one of its incident faces is
selected. This retains each selected triangle and every literal cut edge,
while omitting boundary-parallel occurrences entirely on the other side.
First return retains the old cyclic order and endpoint labels.

For a three-edge face cut, the opposite retained darts form one triangular
cap. Connectedness and spherical Euler balance are separate obligations.
-/
namespace FourColor.NativeFaceSideRotation

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCycleSpace EulerianSphere
open GoertzelV24SeamFaceArc GoertzelV24OrderedCutFaceReturnProfile
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)

def keep (x : R.D) : Prop :=
  side (dartOrbitFace R x) ∨ side (dartOrbitFace R (R.alpha x))

theorem closed (x : R.D) (member : keep R side x) : keep R side (R.alpha x) := by
  simpa only [keep,R.alpha_involutive,or_comm] using member

abbrev Dart := EulerianDartDeletion.Dart R (keep R side)
abbrev Vertex := EulerianDartDeletion.Vertex R (keep R side)
abbrev rotation (outer : Dart R side) :=
  EulerianDartDeletion.rotation R (keep R side) (closed R side) outer

def facial : Perm (Dart R side) := nextHitPerm R.rho (keep R side) *
  EulerianDartDeletion.edge R (keep R side) (closed R side)

theorem facial_eq (outer : Dart R side) : facial R side = (rotation R side outer).phi := rfl

theorem side_kept (x : R.D) (inside : side (dartOrbitFace R x)) : keep R side x := Or.inl inside

theorem facial_step (x : Dart R side) (inside : side (dartOrbitFace R x.val)) :
    facial R side x = ⟨R.phi x.val,side_kept R side _
      (by simpa only [dartOrbitFace_phi_eq] using inside)⟩ := by
  apply Subtype.ext
  change (nextHitPerm R.rho (keep R side)
    ⟨R.alpha x.val,closed R side x.val x.property⟩).val = R.phi x.val
  apply nextHit_apply_of_step
  exact side_kept R side (R.phi x.val)
    (by simpa only [dartOrbitFace_phi_eq] using inside)

theorem side_forward (x : Dart R side) (inside : side (dartOrbitFace R x.val)) :
    side (dartOrbitFace R (facial R side x).val) := by
  rw [facial_step R side x inside]
  simpa only [dartOrbitFace_phi_eq] using inside

theorem true_power (x : Dart R side) (inside : side (dartOrbitFace R x.val)) (n : ℕ) :
    (((facial R side)^n) x).val = (R.phi^n) x.val ∧
      side (dartOrbitFace R (((facial R side)^n) x).val) := by
  induction n with
  | zero => exact ⟨rfl,inside⟩
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    have step := facial_step R side (((facial R side)^n) x) ih.2
    refine ⟨?_,side_forward R side _ ih.2⟩
    exact (congrArg Subtype.val step).trans (by
      change R.phi (((facial R side)^n) x).val = (R.phi^(n+1)) x.val
      rw [ih.1,pow_succ',Perm.mul_apply])

theorem true_period (geometry : Geometry R) (x : Dart R side)
    (inside : side (dartOrbitFace R x.val)) :
    facial R side (facial R side (facial R side x)) = x := by
  apply Subtype.ext
  exact (true_power R side x inside 3).1.trans
    (by simpa [pow_succ] using EulerianDartGeometry.triangular R geometry x.val)

theorem opposite_forward (geometry : Geometry R) (x : Dart R side)
    (outside : ¬ side (dartOrbitFace R x.val)) :
    ¬ side (dartOrbitFace R (facial R side x).val) := by
  intro inside
  have period := true_period R side geometry (facial R side x) inside
  have back : facial R side (facial R side (facial R side x)) = x :=
    (facial R side).injective period
  have again := side_forward R side _ (side_forward R side _ inside)
  exact outside (back ▸ again)

theorem face_ne (x : Dart R side) : facial R side x ≠ x := by
  intro equal
  let across : Dart R side := ⟨R.alpha x.val,closed R side x.val x.property⟩
  have step : R.vertOf (facial R side x).val = R.vertOf (R.alpha x.val) :=
    congrArg Subtype.val (EulerianDartDeletion.vertex_next R (keep R side) across)
  have same := congrArg (fun y : Dart R side => R.vertOf y.val) equal
  exact R.no_self_loops x.val (same.symm.trans step)

abbrev Cut (cut : Finset E) : Prop := ∀ x : R.D,
  R.edgeOf x ∈ cut ↔
    (side (dartOrbitFace R x) ∧ ¬ side (dartOrbitFace R (R.alpha x))) ∨
    (side (dartOrbitFace R (R.alpha x)) ∧ ¬ side (dartOrbitFace R x))

variable (cut : Finset E) (separates : Cut R side cut)

include separates in
theorem cut_kept (x : R.D) (member : R.edgeOf x ∈ cut) : keep R side x := by
  rcases (separates x).mp member with first | second
  · exact Or.inl first.1
  · exact Or.inr second.1

def opposite : Finset (Dart R side) :=
  Finset.univ.filter (fun x => ¬ side (dartOrbitFace R x.val))

include separates in
theorem opposite_is_cut (x : Dart R side) (outside : ¬ side (dartOrbitFace R x.val)) :
    R.edgeOf x.val ∈ cut := by
  have across := x.property.resolve_left outside
  exact (separates x.val).mpr (Or.inr ⟨across,outside⟩)

include separates in
theorem opposite_card : (opposite R side).card = cut.card := by
  apply Finset.card_bij (fun x _ => R.edgeOf x.val)
  · intro x member
    exact opposite_is_cut R side cut separates x ((Finset.mem_filter.mp member).2)
  · intro a ha b hb same
    have af := (Finset.mem_filter.mp ha).2
    have bf := (Finset.mem_filter.mp hb).2
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact Subtype.ext equal
    · have edge := opposite_is_cut R side cut separates b bf
      rcases (separates b.val).mp edge with forward | backward
      · exact (bf forward.1).elim
      · exact (af (reverse ▸ backward.1)).elim
  · intro e member
    let x := chosenDart R e
    have label : R.edgeOf x = e := chosenDart_edgeOf R e
    have edge : R.edgeOf x ∈ cut := label ▸ member
    rcases (separates x).mp edge with forward | backward
    · let y : Dart R side := ⟨R.alpha x,
        cut_kept R side cut separates _ (by simpa only [R.edge_alpha] using edge)⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,forward.2⟩,
        (R.edge_alpha x).trans label⟩
    · let y : Dart R side := ⟨x,cut_kept R side cut separates x edge⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,backward.2⟩,label⟩

include separates in
theorem opposite_three (geometry : Geometry R) (three : cut.card = 3)
    (x : Dart R side) (outside : ¬ side (dartOrbitFace R x.val)) :
    facial R side (facial R side (facial R side x)) = x := by
  let f := facial R side
  let o := opposite R side
  have count : o.card = 3 := (opposite_card R side cut separates).trans three
  have member (n : ℕ) : (f^n) x ∈ o := by
    induction n with
    | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        opposite_forward R side geometry _ (Finset.mem_filter.mp ih).2⟩
  have first : f x ≠ x := face_ne R side x
  have second : f (f x) ≠ x := by
    intro two
    obtain ⟨z,hz,away,apart⟩ : ∃ z ∈ o, z ≠ x ∧ z ≠ f x := by
      by_contra absent
      push Not at absent
      have subset : o ⊆ {x,f x} := by
        intro z hz
        have values := absent z hz
        by_cases same : z = x
        · simp [same]
        · simp only [Finset.mem_insert,Finset.mem_singleton]
          exact Or.inr (values same)
      have bound := Finset.card_le_card subset
      rw [count,Finset.card_pair first.symm] at bound
      omega
    have zNext : f z ∈ o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      opposite_forward R side geometry z (Finset.mem_filter.mp hz).2⟩
    have span : ({x,f x,z} : Finset (Dart R side)) = o := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (member 0)
          (Finset.insert_subset (member 1) (Finset.singleton_subset_iff.mpr hz))
      · simp [count,first.symm,away.symm,apart.symm]
    rw [← span,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at zNext
    rcases zNext with same | same | same
    · exact apart (f.injective (same.trans two.symm))
    · exact away (f.injective same)
    · exact face_ne R side z same
  have third : f (f x) ≠ f x := fun same => first (f.injective same)
  have span : ({x,f x,f (f x)} : Finset (Dart R side)) = o := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (member 0)
        (Finset.insert_subset (member 1) (Finset.singleton_subset_iff.mpr (member 2)))
    · simp [count,first.symm,second.symm,third.symm]
  have last := member 3
  change f (f (f x)) ∈ o at last
  rw [← span,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at last
  rcases last with same | same | same
  · exact same
  · exact (second (f.injective same)).elim
  · exact (third (f.injective same)).elim

include separates in
theorem cube (geometry : Geometry R) (three : cut.card = 3) (x : Dart R side) :
    facial R side (facial R side (facial R side x)) = x := by
  by_cases inside : side (dartOrbitFace R x.val)
  · exact true_period R side geometry x inside
  · exact opposite_three R side cut separates geometry three x inside

end
end FourColor.NativeFaceSideRotation
