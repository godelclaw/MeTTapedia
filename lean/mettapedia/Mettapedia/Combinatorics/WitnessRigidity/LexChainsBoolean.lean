import Mettapedia.Combinatorics.WitnessRigidity.LexChainsBundle
import Mettapedia.Combinatorics.WitnessRigidity.BalancedChainsExistence

/-!
# Balanced systems on Boolean lattices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

open BalancedChains

def weight {m : ℕ} (x : Cube m) : Fin (m+1) := ⟨x.card, Nat.lt_succ_iff.mpr (rank_bound x)⟩

theorem weight_level {m : ℕ} (j : Fin (m+1)) :
    (level weight j).card = m.choose j.val := by
  have eq : level weight j = powersetCard j.val (univ : Cube m) := by
    ext x
    simp [level, mem_powersetCard, Fin.ext_iff, weight]
  rw [eq, card_powersetCard, card_univ, Fintype.card_fin]

theorem boolean (m : ℕ) : System (weight (m := m)) := by
  refine ⟨fun _ _ lt => card_lt_card lt, fun I _ => ?_⟩
  let e := Fintype.equivFin I
  obtain ⟨p,h⟩ := exists_balanced m (Fintype.card I)
  let c := fun i (a : Fin (m+1)) => p (e i) a.val
  have num (x : Cube m) : (visitors weight c x).card = (fibre p x).card := by
    apply card_bij (fun i _ => e i)
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_visitors (r := weight) (c := c) (x := x)).mp hi⟩
    · exact fun _ _ _ _ eq => e.injective eq
    · intro i hi
      refine ⟨e.symm i, mem_visitors.mpr ?_, e.apply_symm_apply _⟩
      simp only [c, e.apply_symm_apply]
      exact (mem_filter.mp hi).2
  refine ⟨c, fun i a => Fin.ext (h.size _ _ (Nat.le_of_lt_succ a.isLt)),
    fun i a b le => h.mono _ _ _ le (Nat.le_of_lt_succ b.isLt), ?_⟩
  intro x y eq
  rw [num, num]
  exact h.near x y (congrArg Fin.val eq)

theorem identity [LinearOrder A] : System (id : A → A) := by
  refine ⟨strictMono_id, fun I _ => ⟨fun _ a => a, fun _ _ => rfl,
    fun _ => monotone_id, fun x y eq => ?_⟩⟩
  change x = y at eq
  subst y
  exact Nat.le_succ _

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
