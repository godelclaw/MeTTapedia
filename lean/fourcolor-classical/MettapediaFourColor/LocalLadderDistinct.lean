import MettapediaFourColor.LocalLadderPanel

/-! The tag on the left of an edge differs from the tag on its right. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem apart (b : Bool) (x : X k) (j : I k)
    (e : j.val ≠ m k - 1) (f : j.val ≠ 2 * m k - 1) : panel b x ≠ roof b j := by
  intro u
  unfold panel at u
  split_ifs at u
  · have a := congrArg Fin.val (roof_inj b u)
    simp only [ray,first,ite_true] at a
    omega
  · have a := congrArg Fin.val (roof_inj b u)
    simp only [ray,last,Bool.false_eq_true,ite_false] at a
    omega
  cases b <;> contradiction

theorem away (b q : Bool) (x y : X k) : panel b x ≠ taken b q y ∧
    panel b x ≠ before b q y := by
  have := wide k
  constructor <;> apply apart <;> simp only [prev,ray,mid] <;>
    split_ifs <;> first | contradiction | omega

theorem step_panels (b : Bool) (y : Y k) : panel b (lo y) ≠ panel b (hi y) := by
  have := wide k
  intro u
  simp only [panel,lo,hi] at u
  split_ifs at u <;> first | omega | cases b <;> contradiction |
    exact (by omega : y.val ≠ y.val + 1) (Prod.mk.inj (Sum.inr.inj u)).2

theorem diff_bar (t : Row k) (j : I k) (i : T) :
    (sides (bar t j) i).1 ≠ (sides (bar t j) i).2 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue]
  · rw [face_up]
    exact fun e => prev_ne j (gap_index e)
  · by_cases s : east t j
    · rw [(face_across t j s).1]
      exact (gap_rung _ _ s).symm
    have d := (east_prev t j).mpr s
    have u := (face_across t _ d).2
    rw [next_prev] at u
    rw [u]
    exact gap_rung _ _ d
  rw [face_down]
  exact fun e => prev_ne j (gap_index e.symm)

theorem different (v : V k) (i : T) :
    mark v i ≠ mark v (i + step v) := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact diff_bar _ _ _
  · have a := away b q x x
    have u : before b q x ≠ taken b q x := fun e => prev_ne _ (roof_inj b e)
    cases q <;> fin_cases i <;> simp [mark,step,clockwise] <;> grind
  have a := away b q (lo y) (hi y)
  have c := away b q (lo y) (lo y)
  have d := away b q (hi y) (hi y)
  have e := away b q (hi y) (lo y)
  have r := step_panels b y
  cases q <;> fin_cases i <;> simp [mark,step,clockwise] <;> grind

end
end FourColor.Augment.Local.Ladder
