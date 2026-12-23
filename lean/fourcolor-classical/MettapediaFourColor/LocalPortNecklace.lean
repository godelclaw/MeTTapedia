import MettapediaFourColor.LocalPortShort

/-!
# Reading a mixed wheel from the rotation

Start at a five immediately following a six. If positions two
and three read six, five, move the start to three. Position two
is now the original five. Thus only three upper rows are needed,
and the degree at position one can be ignored.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


theorem shift {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (R : Data G)
    (cyc : R.IsVertexwiseCyclic) (d : G.Dart) {n : ℕ} (size : G.degree d.fst = n + 5)
    (j i : Index n) :
    petal R (WheelNeighborhood.around R d (-j).val) (-i) = petal R d (-(i+j)) := by
  have move (t : ℕ) :
      WheelNeighborhood.around R (WheelNeighborhood.around R d (-j).val) t =
        WheelNeighborhood.around R d ((-j + (t : Index n))).val := by
    induction t with
    | zero => simp [WheelNeighborhood.around]
    | succ t ih =>
      rw [← WheelNeighborhood.around_step, ih, WheelNeighborhood.around_next R d cyc size
        (by omega), Nat.cast_add,Nat.cast_one,← add_assoc]
      rfl
  change (WheelNeighborhood.around R (WheelNeighborhood.around R d (-j).val) (-i).val).snd =
    (WheelNeighborhood.around R d (-(i+j)).val).snd
  rw [move, Fin.cast_val_eq_self, neg_add_rev]

def widths (b : Index 0 → Bool) (i : Index 0) : ℕ := if b i then 1 else 2

def Covers (b : Index 0 → Bool) :=
  Row.Under Rim56666.shell Rim56666.pick (widths b) ∨
  Row.Under Rim56566.shell Rim56566.pick (widths b) ∨
  Row.Under Rim56556.shell Rim56556.pick (widths b)

theorem transition {n : ℕ} (b : Index n → Bool) (on : b 0 = true)
    (mixed : ¬ ∀ i, b i = true) : ∃ j, b j = true ∧ b (j-1) = false := by
  by_contra! h
  have prev (r : ℕ) : b (-(r : Index n)) = true := by
    induction r with
    | zero => simpa using on
    | succ r ih =>
      rw [Nat.cast_add,Nat.cast_one,neg_add_rev,add_comm,← sub_eq_add_neg]
      simpa using h _ ih
  apply mixed
  intro i
  simpa only [Fin.cast_val_eq_self, neg_neg] using prev (-i).val

theorem position (b : Index 0 → Bool) (on : b 0 = true) (off : b 4 = false)
    (use : b 3 = true → b 2 = true) : Covers b := by
  have eq : b = ![true,b 1,b 2,b 3,false] := by
    funext j
    fin_cases j <;> first | exact on | exact off | rfl
  rw [eq]
  cases two : b 2 with
  | false =>
    have three : b 3 = false := Bool.eq_false_iff.mpr (fun bad => by
      have := use bad
      simp [two] at this)
    rw [three]
    left
    generalize b 1 = t
    cases t <;> unfold Row.Under <;> simp only [Rim56666.chosen] <;> decide +kernel
  | true =>
    cases b 3
    · right; left
      generalize b 1 = t
      cases t <;> unfold Row.Under <;> simp only [Rim56566.chosen] <;> decide +kernel
    · right; right
      generalize b 1 = t
      cases t <;> unfold Row.Under <;> simp only [Rim56556.chosen] <;> decide +kernel

theorem necklaces (b : Index 0 → Bool) (on : b 0 = true) (mixed : ¬ ∀ i, b i = true) :
    ∃ j, Covers (fun i => b (i+j)) := by
  obtain ⟨j,h,g⟩ := transition b on mixed
  by_cases use : b (3+j) = true → b (2+j) = true
  · refine ⟨j, position _ (by simpa using h) ?_ use⟩
    rwa [add_comm,show (4 : Index 0) = -1 by decide,← sub_eq_add_neg]
  push Not at use
  refine ⟨3+j, position _ (by simpa using use.1) ?_ ?_⟩
  · rw [← add_assoc,show (4 : Index 0) + 3 = 2 by decide]
    simpa using use.2
  · intro _
    rwa [← add_assoc,show (2 : Index 0) + 3 = 0 by decide,zero_add]

end
end FourColor.Augment.Local.Port.Wheel
