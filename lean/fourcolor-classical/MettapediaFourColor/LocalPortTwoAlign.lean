import MettapediaFourColor.LocalPortTwoChoice

/-!
# Rotation of the two runs

The matched wheel reads forward. The partition reads backward.
The signs in the two formulae account for the difference before
either construction touches the embedded graph.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

variable {n : ℕ} {x y : Index n} {p : Index n → ℕ}

def Profile (p : Index n → ℕ) (x y : Index n) :=
  ∀ i, p i = if i = x ∨ i = y then 6 else 5

def Cut (p : Index n → ℕ) :=
  ∃ (j : Index n) (a b : ℕ), Shape (n + 5) a b ∧
    ∀ i, p (-(i + j)) = width a b i + 4

def EvenCut (p : Index n → ℕ) :=
  ∃ (j : Index n) (q : Finset (Index n)), Even (n + 5) ∧ (∀ i ∈ q, i + 1 ∉ q) ∧
    ∀ i, p (i - j) = if i ∈ q ∨ i - 1 ∈ q then 5 else 6

theorem Profile.reverse (f : Profile p x y) : Profile p y x := fun i => by
  simp only [f i,or_comm]

theorem backward (f : Profile p x y) {a b : ℕ} (form : Shape (n + 5) a b)
    (e : b = a + (x - y).val) : Cut p := by
  let j := -x - (a : Index n)
  obtain ⟨less,top,_⟩ := form.range
  have shift : (b : Index n) = (a : Index n) + (x - y) := by
    rw [e,Nat.cast_add,Fin.cast_val_eq_self]
  refine ⟨j,a,b,form,?_⟩
  intro i
  have L : -(i + j) = x ↔ i.val = a := by
    have e : -(i + j) = x ↔ i = (a : Index n) := by
      rw [neg_eq_iff_eq_neg,← eq_sub_iff_add_eq,show -x - j = a by unfold j; abel]
    rw [e,Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have R : -(i + j) = y ↔ i.val = b := by
    have e : -(i + j) = y ↔ i = (b : Index n) := by
      rw [neg_eq_iff_eq_neg,← eq_sub_iff_add_eq,shift]
      unfold j
      abel
    rw [e,Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt top]
  simp only [f _,L,R]
  unfold width
  split <;> rfl

theorem forward (f : Profile p x y) (even : Even (n + 5)) (odd : (x - y).val % 2 = 1) :
    EvenCut p := by
  obtain ⟨disj,covers⟩ := matching even odd (x - y).isLt
  refine ⟨-y,marking (x - y).val,even,disj,?_⟩
  intro i
  have L : i - -y = x ↔ i.val = (x - y).val := by
    rw [sub_neg_eq_add,← eq_sub_iff_add_eq,Fin.ext_iff]
  have R : i - -y = y ↔ i.val = 0 := by
    rw [sub_neg_eq_add,add_eq_right,Fin.ext_iff,Fin.val_zero]
  simp only [f _,L,R,covers]
  split_ifs <;> first | rfl | tauto

theorem align (f : Profile p x y) (ne : x ≠ y) (prev : x ≠ y + 1) (next : y ≠ x + 1) :
    EvenCut p ∨ Cut p := by
  have diff : x - y ≠ 0 := sub_ne_zero.mpr ne
  have opp : (y - x).val = n + 5 - (x - y).val := by
    rw [← neg_sub x y]
    simp only [Fin.val_neg,diff,↓reduceIte]
  have distance (i j : Index n) (u : i ≠ j) (v : i ≠ j + 1) : 2 ≤ (i - j).val := by
    have z := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr u)
    have one : (i - j).val ≠ 1 := by
      intro e
      have eq : i - j = 1 := Fin.ext (by rw [e,Fin.val_one])
      exact v (by rw [sub_eq_iff_eq_add.mp eq,add_comm])
    omega
  have right := distance y x ne.symm next
  rcases choose (N := n + 5) (distance x y ne prev) (by omega) with ⟨ev,od⟩|⟨a,t⟩|⟨a,t⟩
  · exact .inl (forward f ev od)
  · exact .inr (backward f t rfl)
  exact .inr (backward f.reverse t (by omega))

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
