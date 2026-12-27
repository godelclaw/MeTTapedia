import Mettapedia.Combinatorics.WitnessRigidity.BranchCountLists

/-!
# How many lists have full projections?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

def Feasible (a B r : ℝ) (m : ℕ) :=
  (m+1 : ℝ) * (a^m * B^2) * (3 * (2/3:ℝ)^(m+1)) ≤ (1-r)*r^m

variable {G : Net V} {u v w : V} {m : ℕ} {p : V → V → ℝ} {a B : ℝ}

variable [Fintype V] {r : ℝ}

theorem degree (G : Net V) (m : ℕ) (v : V) :
    (univ.filter fun l : Route G m => v ∈ trace G m l).card ≤ (through G v m).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro l hl
    exact mem_filter.mpr ⟨l.property,(mem_filter.mp hl).2⟩
  exact Subtype.val_injective.injOn

theorem Growth.abundance (h : Growth G p a B) (g : Clear G m) (pos : 0 < r)
    (test : Feasible a B r m) :
    (3*r)^Fintype.card V ≤ (hits (Full (edge G)) : ℝ) := by
  let d := univ.sup (fun v => (through G v m).card)
  have size (v : V) : (through G v m).card ≤ d :=
    le_sup (f := fun v => (through G v m).card) (mem_univ v)
  have max : (d:ℝ) ≤ (m+1:ℝ)*(a^m * B^2) := by
    rcases isEmpty_or_nonempty V with t | t
    · have eq : d = 0 := by simp [d]
      rw [eq,Nat.cast_zero]
      have := h.pos
      positivity
    obtain ⟨v,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty (fun v => (through G v m).card)
    exact (show (d:ℝ) = _ by exact_mod_cast eq).trans_le (h.incidence v m)
  have le : (d:ℝ) * (3 * (2/3:ℝ)^(m+1)) ≤ (1-r)*r^m :=
    (mul_le_mul_of_nonneg_right max (by positivity)).trans test
  have count := path_count (trace G m) pos le (fun l => (mem_tails.mp l.property).1)
    (fun l => ((mem_tails.mp l.property).2 : Trail G l.val).simple g
      (((mem_tails.mp l.property).1.le).trans (by omega)))
    (fun v => (degree _ _ v).trans (size v))
  apply count.trans
  exact_mod_cast hits_sub (fun _ free => full g free)

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
