import Mathlib.Order.Lattice.Nat
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapTight

/-!
# Maximum width of a distinct pair cover at a given row budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


def Possible (m k n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (V : Finset (Finset I)), Fintype.card I = n ∧
    Recognizes V k ∧ V.card ≤ m

def largest (m k : ℕ) := sSup {n | Possible m k n}

theorem bounded (m k : ℕ) : BddAbove {n | Possible m k n} := by
  refine ⟨(m+1)*k,?_⟩
  rintro n ⟨I,_,V,rfl,hv,hm⟩
  exact hv.bound (by nlinarith)

theorem maximal (m k : ℕ) : Possible m k (largest m k) := by
  apply Nat.sSup_mem (s := {n | Possible m k n}) _ (bounded m k)
  exact ⟨0,Fin 0,inferInstance,∅,Fintype.card_fin _,
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩,by simp⟩

theorem Possible.le (h : Possible m k n) : n ≤ largest m k :=
  le_csSup (bounded m k) h

variable [Fintype I]

theorem width_le (hv : Recognizes V k) (hm : V.card ≤ m) :
    Fintype.card I ≤ largest m k :=
  Possible.le ⟨I,inferInstance,V,rfl,hv,hm⟩

theorem sources_le (hv : Recognizes V (k+1)) (hm : V.card ≤ m) :
    (sources V).card ≤ largest m k := by
  simpa only [Fintype.card_coe] using width_le (restricted hv) ((project_size ..).trans hm)

theorem largest_bound (m k : ℕ) :
    largest m k*(largest m k-1) ≤ m*(k*(k-1)) := by
  obtain ⟨J,_,U,he,hv,hm⟩ := maximal m k
  rw [← he]
  exact (ArrayScale.pair_count (U := U) (fun i j _ => hv.meets i j) hv.small).trans
    (Nat.mul_le_mul_right _ hm)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
