import MettapediaFourColor.StraightPoleIndependent

/-!
# The cost of deleting a large vertex from the budget test
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

theorem one_lost (d : ℕ) : allowanceAt d ≤ allowanceAt (d+1) + 6 := by
  unfold allowanceAt quota
  split_ifs <;> omega

theorem charge_monotone {d m k : ℕ} (le : d ≤ m) (room : 6*m ≤ allowanceAt m + k) :
    6*d ≤ allowanceAt d + k :=
  (Nat.mul_le_mul_left 6 le).trans (room.trans (Nat.add_le_add_right (allowance_anti le) k))

omit [Fintype W] [G.LocallyFinite] in
theorem insert_price (G : SimpleGraph W) {s : Finset W} {x : W} (fresh : x ∉ s) :
    bill G s + allowanceAt (links G s x).card ≤
    bill G (insert x s) + 6 * (links G s x).card := by
  have off : links G (insert x s) x = links G s x := by simp [links,Finset.filter_insert]
  have pay : bill G s ≤
      ∑ y ∈ s, (allowanceAt (links G (insert x s) y).card +
        if G.Adj x y then 6 else 0) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases edge : G.Adj x y
    · have eq : links G (insert x s) y = insert x (links G s y) := by
        simp [links,Finset.filter_insert,edge.symm]
      rw [ite_eq_left edge,eq,Finset.card_insert_of_notMem
        (fun h => fresh (links_subset _ _ h))]
      exact one_lost _
    have eq : links G (insert x s) y = links G s y := by
      have ne : ¬ G.Adj y x := fun h => edge h.symm
      simp [links,Finset.filter_insert,ne]
    rw [eq,ite_eq_right edge,Nat.add_zero]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm _ 6] at pay
  change bill G s ≤ (∑ y ∈ s, allowanceAt (links G (insert x s) y).card) +
    6 * (links G s x).card at pay
  unfold bill at *
  rw [Finset.sum_insert fresh,off]
  omega

omit [Fintype W] [G.LocallyFinite] in
theorem bill_shrink {s t : Finset W} {k : ℕ} (sub : s ⊆ t)
    (room : ∀ x ∈ t, 6 * (links G t x).card ≤ allowanceAt (links G t x).card + k) :
    bill G s ≤ bill G t + k * (t.card - s.card) := by
  induction t using Finset.strongInductionOn with
  | _ u recu =>
    by_cases same : u ⊆ s
    · rw [Finset.Subset.antisymm sub same]
      simp
    obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp same
    let t := u.erase x
    have h : s ⊆ t := Finset.subset_erase.mpr ⟨sub,miss⟩
    have fresh : x ∉ t := Finset.notMem_erase _ _
    have ih := recu t (Finset.erase_ssubset hx) h
    have eq : u = insert x t := (Finset.insert_erase hx).symm
    rw [eq] at room ⊢
    have le (y) : (links G t y).card ≤ (links G (insert x t) y).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have previous := ih (fun y hy => charge_monotone (le y)
      (room y (Finset.mem_insert_of_mem hy)))
    have cost := charge_monotone (le x) (room x (Finset.mem_insert_self _ _))
    have pay := insert_price G fresh
    have size : s.card ≤ t.card := Finset.card_le_card h
    rw [Finset.card_insert_of_notMem fresh,show t.card+1-s.card = t.card-s.card+1 by omega,
      Nat.mul_add,Nat.mul_one]
    omega

end
end FourColor.Augment.Local.Straight.Surround
