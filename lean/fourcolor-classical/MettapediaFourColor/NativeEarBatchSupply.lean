import MettapediaFourColor.NativeEarBatchForm

/-!
# Geometry supplies joint deletion of every independent family of native ears

Every remaining selected vertex retains degree three after deleting one
independent ear. Induction on the selected cardinality constructs actual
native spherical maps. The resulting degree and dart accounts are uniform
in the number of ears and retain complete shared colouring witnesses.
-/
namespace FourColor.NativeEarBatch

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

theorem supplied (selected : Finset V) (geometry : Geometry R)
    (three : ∀ v ∈ selected, degree R v = 3)
    (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ (rotationPrimalGraph R).Adj u v) :
    Nonempty (Form R selected) := by
  generalize size : selected.card = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases empty : selected = ∅
    · subst selected
      exact ⟨identity R geometry⟩
    · obtain ⟨v,member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry v
      have nativeThree : degree R (R.vertOf d) = 3 := by rw [source]; exact three v member
      let S := NativeThreeStar.reduced R d geometry nativeThree
      let remaining := selected.erase v
      let lifted := lift R d remaining
      have absent : R.vertOf d ∉ remaining := by simp [remaining,source]
      have card : lifted.card = remaining.card :=
        lift_card R d geometry nativeThree remaining absent
      have smaller : lifted.card < n := by
        have count := Finset.card_erase_add_one member
        change remaining.card + 1 = selected.card at count
        omega
      have nextThree : ∀ w ∈ lifted, degree S w = 3 := by
        intro w kept
        have original : w.val ∈ remaining := (Finset.mem_filter.mp kept).2
        have old := three w.val (Finset.mem_erase.mp original).2
        have far : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) w.val := by
          rw [source]
          exact independent v member w.val (Finset.mem_erase.mp original).2
        have balance := NativeThreeStar.degree_loss R d geometry nativeThree w
        rw [ite_eq_right far,Nat.add_zero,old] at balance
        exact balance
      have nextIndependent : ∀ u ∈ lifted, ∀ w ∈ lifted,
          ¬ (rotationPrimalGraph S).Adj u w := by
        intro u hu w hw edge
        have first := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).2).2
        have second := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).2).2
        exact independent u.val first w.val second
          ((NativeThreeStar.induced_adjacency R d geometry nativeThree u w).mp edge)
      obtain ⟨F⟩ := ih lifted.card smaller S lifted
        (NativeThreeStar.sphere_reduced R d geometry nativeThree) nextThree nextIndependent rfl
      have restored : insert (R.vertOf d) remaining = selected := by
        rw [source]
        exact Finset.insert_erase member
      rw [← restored]
      exact ⟨prepend R d geometry nativeThree remaining absent F⟩

theorem strict (selected : Finset V) (F : Form R selected) (positive : selected.Nonempty) :
    Nat.card F.map.D < Nat.card R.D := by
  have count := F.dart_count
  have atLeast := Finset.card_pos.mpr positive
  simp only [Nat.card_eq_fintype_card]
  omega

end
end FourColor.NativeEarBatch
