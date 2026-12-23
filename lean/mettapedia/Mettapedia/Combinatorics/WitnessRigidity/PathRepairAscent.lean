import Mettapedia.Combinatorics.WitnessRigidity.PathRepairBarrier

/-!
# Forward steps with a local budget and a protected first tick
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def Safe (n b : ℕ) (x : Clock) : Prop :=
  bill n x ≤ b ∧ (∀ i < n, (drift x i).natAbs ≤ 1) ∧ (0 ≤ x 0 ∧ x 0 ≤ 1)

def Tick (n : ℕ) (x y : Clock) : Prop :=
  ∃ i ≤ n, y i = x i + 1 ∧ ∀ j ≤ n, j ≠ i → x j = y j

structure Advance (n b : ℕ) (x y : Clock) : Prop where
  left : Safe n b x
  right : Safe n b y
  tick : Tick n x y
  protectedHead : x 0 ≠ y 0 → bill n x ≤ 1 ∧ bill n y ≤ 1

abbrev Route (n b : ℕ) := Relation.TransGen (Advance n b)

theorem Tick.near (h : Tick n x y) : Near n x y := by
  obtain ⟨i,hi,he,ha⟩ := h
  exact ⟨i,hi,by omega,ha⟩

theorem Tick.ordered (h : Tick n x y) (j : ℕ) (hle : j ≤ n) : x j ≤ y j := by
  obtain ⟨i,hi,he,ha⟩ := h
  by_cases hj : j = i
  · subst j; omega
  exact (ha _ hle hj).le

theorem Tick.first (h : Tick n x y) (hd : x 0 ≠ y 0) : y 0 = x 0 + 1 := by
  obtain ⟨i,_,he,ha⟩ := h
  by_cases hi : 0 = i
  · rwa [hi]
  exact (hd (ha 0 (Nat.zero_le _) hi)).elim

theorem Advance.join (h : Advance n b x y) (k : Advance n b y z) : Route n b x z :=
  .tail (.single h) k

theorem middle (hx : Safe n b x) (hy : Safe n b y)
    (hy₁ : y 1 = x 1+1) (ha : ∀ j, j ≠ 1 → x j = y j) (hn : 1 ≤ n) :
    Advance n b x y :=
  ⟨hx,hy,⟨1,hn,hy₁,fun j _ => ha j⟩,fun h => False.elim (h (ha 0 (by decide)))⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
