import MettapediaFourColor.LocalPortShort

/-!
# Reading a mixed wheel from the rotation

There are eight cyclic binary necklaces of length five. After the
constant hexagonal necklace, two have the paired form and five have
the contracted seams above. The starting dart may be arbitrary.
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

abbrev Pairing (b : Index 0 → Bool) (S : Finset (Index 0)) :=
  ∀ i, b (-i) = true ↔ i ∈ S ∨ i-1 ∈ S

abbrev Acts {k : ℕ} (b : Index 0 → Bool) (L : Layout 0 k) :=
  ∀ i, (if b i then 5 else 6 : ℕ) = L.width i + 4

abbrev Covers (b : Index 0 → Bool) :=
  (∀ i, b i = false) ∨ Pairing b {4} ∨ Pairing b {2,4} ∨
  Acts b Rim56666.shell ∨ Acts b Rim56566.shell ∨ Acts b Rim55566.shell ∨
  Acts b Rim56556.shell ∨ Acts b Rim55555.shell

theorem necklaces (b : Index 0 → Bool) : ∃ j, Covers (fun i => b (i+j)) := by
  have check : ∀ a c d e f : Bool, ∃ j : Index 0,
      Covers (fun i => ![a,c,d,e,f] (i+j)) := by decide +kernel
  have eq : b = ![b 0,b 1,b 2,b 3,b 4] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ check (b 0) (b 1) (b 2) (b 3) (b 4)

end
end FourColor.Augment.Local.Port.Wheel
