import MettapediaFourColor.NativeFaceSideRotation
import MettapediaFourColor.NativeSimpleCore

/-!
# A simple four-edge face cut has one quadrilateral boundary orbit

Retaining one face side keeps its triangles. Every opposite retained dart
lies on the literal cut. Simplicity prevents a two-step boundary return:
it would keep both orientations of a cut edge on the opposite side. Four
cut edges therefore make one four-cycle, rather than two two-cycles.
-/
namespace FourColor.NativeFourSideFaces

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)

local notation "f" => facial R side
local notation "O" => opposite R side

theorem source_step (x : Dart R side) :
    R.vertOf ((f) x).val = R.vertOf (R.alpha x.val) := by
  let across : Dart R side := ⟨R.alpha x.val,closed R side x.val x.property⟩
  exact congrArg Subtype.val (EulerianDartDeletion.vertex_next R (keep R side) across)

theorem opposite_not_two (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
    (x : Dart R side) (outside : ¬ side (dartOrbitFace R x.val)) :
    (f) ((f) x) ≠ x := by
  intro returned
  have target : R.vertOf (R.alpha ((f) x).val) = R.vertOf x.val :=
    (source_step R side ((f) x)).symm.trans
      (congrArg (fun y : Dart R side => R.vertOf y.val) returned)
  have reverse : ((f) x).val = R.alpha x.val := by
    apply simple
    · exact source_step R side x
    · simpa only [R.alpha_involutive] using target
  have selected : side (dartOrbitFace R (R.alpha x.val)) := x.property.resolve_left outside
  exact opposite_forward R side geometry x outside (reverse.symm ▸ selected)

variable (cut : Finset E) (separates : Cut R side cut)

include separates in
theorem period (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
    (four : cut.card = 4) (x : Dart R side)
    (outside : ¬ side (dartOrbitFace R x.val)) : (f) ((f) ((f) ((f) x))) = x := by
  have count : (O).card = 4 := (opposite_card R side cut separates).trans four
  have member (n : ℕ) : ((f)^n) x ∈ O := by
    induction n with
    | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        opposite_forward R side geometry _ (Finset.mem_filter.mp ih).2⟩
  have first : (f) x ≠ x := face_ne R side x
  have second : (f) ((f) x) ≠ x := opposite_not_two R side geometry simple x outside
  have third : (f) ((f) x) ≠ (f) x := fun same => first ((f).injective same)
  have notThree : (f) ((f) ((f) x)) ≠ x := by
    intro returned
    obtain ⟨z,hz,away,apart,last⟩ : ∃ z ∈ O,
        z ≠ x ∧ z ≠ (f) x ∧ z ≠ (f) ((f) x) := by
      by_contra absent
      push Not at absent
      have subset : O ⊆ {x,(f) x,(f) ((f) x)} := by
        intro z hz
        by_cases zero : z = x
        · simp [zero]
        by_cases one : z = (f) x
        · simp [one]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact Or.inr (Or.inr (absent z hz zero one))
      have bound := (Finset.card_le_card subset).trans Finset.card_le_three
      rw [count] at bound
      omega
    have span : ({x,(f) x,(f) ((f) x),z} : Finset (Dart R side)) = O := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (member 0) (Finset.insert_subset (member 1)
          (Finset.insert_subset (member 2) (Finset.singleton_subset_iff.mpr hz)))
      · simp [count,first.symm,second.symm,third.symm,away.symm,apart.symm,last.symm]
    have next : (f) z ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      opposite_forward R side geometry z (Finset.mem_filter.mp hz).2⟩
    rw [← span,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at next
    rcases next with same | same | same | same
    · exact last ((f).injective (same.trans returned.symm))
    · exact away ((f).injective same)
    · exact apart ((f).injective same)
    · exact face_ne R side z same
  have notThreeOne : (f) ((f) ((f) x)) ≠ (f) x :=
    fun same => second ((f).injective same)
  have notThreeTwo : (f) ((f) ((f) x)) ≠ (f) ((f) x) :=
    fun same => third ((f).injective same)
  have span : ({x,(f) x,(f) ((f) x),(f) ((f) ((f) x))} : Finset (Dart R side)) = O := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (member 0) (Finset.insert_subset (member 1)
        (Finset.insert_subset (member 2) (Finset.singleton_subset_iff.mpr (member 3))))
    · simp [count,first.symm,second.symm,third.symm,notThree.symm,
        notThreeOne.symm,notThreeTwo.symm]
  have last := member 4
  change (f) ((f) ((f) ((f) x))) ∈ O at last
  rw [← span,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at last
  rcases last with same | same | same | same
  · exact same
  · exact (notThree ((f).injective same)).elim
  · exact (notThreeOne ((f).injective same)).elim
  · exact (notThreeTwo ((f).injective same)).elim

include separates in
theorem orbit (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
    (four : cut.card = 4) (x : Dart R side)
    (outside : ¬ side (dartOrbitFace R x.val)) :
    Function.Injective (fun i : Fin 4 => ((f)^i.val) x) ∧
      ∀ y ∈ O, ∃ i : Fin 4, ((f)^i.val) x = y := by
  have returned := period R side cut separates geometry simple four x outside
  have one := face_ne R side x
  have two := opposite_not_two R side geometry simple x outside
  have three : (f) ((f) ((f) x)) ≠ x := by
    intro same
    have fixed : (f) x = x := (congrArg (f) same).symm.trans returned
    exact one fixed
  have injective : Function.Injective (fun i : Fin 4 => ((f)^i.val) x) := by
    intro i j same
    fin_cases i <;> fin_cases j
    all_goals simp only [pow_zero,pow_succ,
      Perm.mul_apply,Perm.one_apply] at same
    all_goals first
      | rfl
      | exact (one same).elim
      | exact (one same.symm).elim
      | exact (two same).elim
      | exact (two same.symm).elim
      | exact (three same).elim
      | exact (three same.symm).elim
      | exact (one ((f).injective same)).elim
      | exact (one ((f).injective same.symm)).elim
      | exact (two ((f).injective same)).elim
      | exact (two ((f).injective same.symm)).elim
      | exact (one ((f).injective ((f).injective same))).elim
      | exact (one ((f).injective ((f).injective same.symm))).elim
  refine ⟨injective,?_⟩
  have member (n : ℕ) : ((f)^n) x ∈ O := by
    induction n with
    | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        opposite_forward R side geometry _ (Finset.mem_filter.mp ih).2⟩
  have image : Finset.univ.image (fun i : Fin 4 => ((f)^i.val) x) = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact member i.val
    · rw [Finset.card_image_of_injective _ injective,Finset.card_univ,
        opposite_card R side cut separates,four]
      decide
  intro y hy
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp (image.symm ▸ hy)
  exact ⟨i,same⟩

end
end FourColor.NativeFourSideFaces
