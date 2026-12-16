import Mettapedia.Combinatorics.WitnessRigidity.ThresholdGeneration

/-!
# Full coverage with prescribed Hamming weights

Collecting restrictions over a band and demanding full coverage
on each separate layer are different problems. Both reduce to the
same pair of threshold constraints.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {c n P Q d m U V : ℕ} {D E : Diagram}
variable {i j k w : ℕ}

/-- The union of the layers at k through k+w is sufficient. -/
def Fixed (c n k w : ℕ) :=
  ∃ D, Formula D ∧ D.c = c ∧ D.n = n ∧ D.count (D.band k w) = 2^c + 1

/-- Each layer at i through j is sufficient by itself. -/
def EveryLayer (c n i j : ℕ) :=
  ∃ D, Formula D ∧ D.c = c ∧ D.n = n ∧
    ∀ k, i ≤ k → k ≤ j → D.count (D.band k 0) = 2^c + 1

theorem fixed_iff (d : 3 ≤ c) (h : k ≤ n) : Fixed c n k w ↔ Region c n (k+w) (n-k) := by
  rw [← thresholds_iff d]
  constructor
  · rintro ⟨D,t,rfl,rfl,z⟩
    exact ⟨D,t,rfl,rfl,(Diagram.band_supply t h).mp ((Diagram.covers_iff t _ _).mpr z)⟩
  rintro ⟨D,t,rfl,rfl,z⟩
  exact ⟨D,t,rfl,rfl,(Diagram.covers_iff t _ _).mp ((Diagram.band_supply t h).mpr z)⟩

theorem every_iff (d : 3 ≤ c) (l : i ≤ j) (h : j ≤ n) :
    EveryLayer c n i j ↔ Region c n i (n-j) := by
  rw [← thresholds_iff d]
  constructor
  · rintro ⟨D,t,rfl,rfl,z⟩
    exact ⟨D,t,rfl,rfl,(Diagram.layers_supply t l h).mp
      fun k u v => (Diagram.covers_iff t k _).mpr (z k u v)⟩
  rintro ⟨D,t,rfl,rfl,z⟩
  exact ⟨D,t,rfl,rfl,fun k u v => (Diagram.covers_iff t k _).mp
    ((Diagram.layers_supply t l h).mpr z k u v)⟩

/-- For a prescribed single layer, both extreme distances must
satisfy two additional inequalities. -/
theorem prescribed (d : 3 ≤ c) (h : k ≤ n) : Fixed c n k 0 ↔
    5*c ≤ 3*n ∧ c ≤ 2*min k (n-k) ∧ 4*c ≤ 2*n + min k (n-k) := by
  rw [fixed_iff d h]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_⟩
    omega
  rintro ⟨_,_,_⟩
  constructor <;> omega

/-- Sharp cost of w+1 layers that each realize all 2^c+1 functions.
The centered band gives a witness whenever any position works. -/
theorem consecutive (d : 3 ≤ c) :
    (∃ i, i+w ≤ n ∧ EveryLayer c n i (i+w)) ↔
      5*c+2*w ≤ 3*n ∧ 2*((c+1)/2)+w ≤ n := by
  constructor
  · rintro ⟨i,h,e⟩
    obtain ⟨_,_,_,_,_,_,_,_⟩ := (every_iff d (Nat.le_add_right i w) h).mp e
    omega
  rintro ⟨x,y⟩
  let i := (n-w)/2
  have h : i+w ≤ n := by unfold i; omega
  refine ⟨i,h,(every_iff d (Nat.le_add_right i w) h).mpr ?_⟩
  unfold i
  constructor <;> omega

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
