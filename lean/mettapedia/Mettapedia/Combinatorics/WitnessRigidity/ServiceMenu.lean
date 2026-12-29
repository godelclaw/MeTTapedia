import Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoCost

/-!
# A pair of crossed isolating lists on 27 singleton rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


abbrev Symbol := Fin 3

def cell (a b : Symbol) : ℕ := ![![1,1,1],![2,3,7],![3,2,7]] a b

abbrev Row := Σ z : Symbol × Symbol, Fin (cell z.1 z.2)

def test (x y : Row) := y = x

def indexOf (c : Bool) (x : Row) := if c then x.1.2 else x.1.1

def menu (c : Bool) (z : Symbol) := univ.filter (fun x => indexOf c x = z)

def W (c : Bool) : Symbol → ℚ := if c then ![6,6,15] else ![3,12,12]

theorem row_count : Fintype.card Row = 27 := by
  simp [Row,Fintype.card_sigma,Fintype.sum_prod_type,Fin.sum_univ_succ,cell]

theorem success (c : Bool) (x : Row) (z : Symbol) :
    successes test (menu c) x z ↔ indexOf c x = z := by
  rw [successes,alone_success (R := test x) (d := x) (fun _ => Iff.rfl)]
  simp [menu]

theorem partitioned (c : Bool) : partitions (successes test (menu c)) := by
  intro x
  simp_rw [success]
  exact ⟨indexOf c x,rfl,fun _ h => h.symm⟩

theorem crossed : Crossed (fun c => successes test (menu c)) := by
  have hp (i j : Symbol) : 0 < cell i j := by
    fin_cases i <;> fin_cases j <;> decide
  intro a
  refine ⟨⟨(a false,a true),⟨0,hp _ _⟩⟩,fun c => (success _ _ _).mpr ?_⟩
  cases c <;> rfl

theorem loads (c : Bool) : loadAt (successes test (menu c)) = W c := by
  funext z
  rw [load_sum,Fintype.sum_sigma]
  simp only [success,indexOf,Fintype.sum_prod_type]
  cases c <;> fin_cases z <;>
    norm_num [Fin.sum_univ_succ,cell,W,Finset.sum_const]

variable {n : ℕ}

abbrev Rule (n : ℕ) := (Fin n → Symbol) → Fin n → Bool

def admissible (M : Rule n) := Valid (joint n test) (spliceList menu M)

theorem admissible_iff (M : Rule n) : admissible M ↔ Separated M :=
  splice_valid partitioned crossed

theorem bill_iff {M : Rule n} (h : admissible M) (k b : ℕ) :
    Shortfall ask (offers (successes (joint n test) (spliceList menu M))) k b ↔
      bill W M k ≤ b := by
  rw [splice_success,load_slots (adaptive_partitions partitioned ((admissible_iff M).mp h).resolves),
    load_adaptive]
  simp only [loads,bill]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
