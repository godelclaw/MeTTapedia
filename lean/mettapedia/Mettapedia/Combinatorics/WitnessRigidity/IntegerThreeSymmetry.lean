import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeRelations

/-!
# A common nonzero skew would put every active factor in one plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

theorem common_plane (h : Represents d X Y Z) (l : Line X)
    {p q : F} {r : T} (ne : skew Y Z p q r ≠ 0) (u i : F) (s : T) :
    skew Y Z p q r * cell Y Z u i s =
      skew Y Z u q r * cell Y Z p i s + skew Y Z p u r * cell Y Z q i s := by
  by_cases e : skew Y Z p q s = 0
  · have a := vanishes h l (skew_null h p q) ne e
    simp [a]
  have slide (j k : F) : skew Y Z p q s * skew Y Z j k r =
      skew Y Z p q r * skew Y Z j k s :=
    l _ _ (skew_null h p q) (skew_null h j k) s r
  apply mul_left_cancel₀ e
  rw [mul_add,← mul_assoc,← mul_assoc _ _ (cell Y Z p i s),
    ← mul_assoc _ _ (cell Y Z q i s),slide u q,slide p u,
    mul_comm (skew Y Z p q s),mul_assoc,det_row p q u i s,mul_add,mul_assoc,mul_assoc]

theorem symmetric (h : Represents d X Y Z) (l : Line X) (nz : d ≠ 0)
    (p q : F) (r : T) : cell Y Z p q r = cell Y Z q p r := by
  by_cases same : p = q
  · rw [same]
  obtain ⟨u,hp,hq⟩ := (show ∀ p q : F, ∃ u : F, u ≠ p ∧ u ≠ q by decide) p q
  by_contra e
  have ne : skew Y Z p q r ≠ 0 := sub_ne_zero.mpr e
  have a : skew Y Z p q r * entry d q u p =
      skew Y Z u q r * entry d q p p + skew Y Z p u r * entry d q q p := by
    rw [← h,← h,← h,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    have g := congrArg (X q s * ·) (common_plane h l ne u p s)
    unfold cell at g
    simp only [mul_add] at g
    simpa only [mul_left_comm,mul_comm,mul_assoc] using g
  simp [entry,Ne.symm same,hp,hq.symm] at a
  exact ne (a.resolve_right nz)

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
