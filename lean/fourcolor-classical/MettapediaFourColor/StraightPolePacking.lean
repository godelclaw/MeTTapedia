import MettapediaFourColor.StraightPoleSubset

/-!
# A greedy packing of large vertices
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

def Separate (G : SimpleGraph W) (s : Finset W) :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

theorem block_price (m : ℕ) : (m+1) * allowanceAt m ≤ 51 := by
  by_cases h : 5 ≤ m
  · have eq : allowanceAt m = 0 := by unfold allowanceAt quota; split_ifs <;> omega
    simp [eq]
  interval_cases m <;> decide

omit [Fintype W] [G.LocallyFinite] in
theorem links_subset (s : Finset W) (x : W) : links G s x ⊆ s :=
  Finset.filter_subset _ _

omit [Fintype W] [G.LocallyFinite] in
/-- The selected vertex and all its neighbours together cost at most 51.
On the rest, removing neighbours can only increase the new allowance. -/
theorem remove_block {s : Finset W} {x : W} (hx : x ∈ s)
    (least : ∀ y ∈ s, (links G s x).card ≤ (links G s y).card) :
    bill G s ≤ 51 + bill G (s \ insert x (links G s x)) := by
  let d := links G s x
  let t := insert x d
  have sub : t ⊆ s := Finset.insert_subset hx (links_subset _ _)
  have size : t.card = d.card + 1 := Finset.card_insert_of_notMem (by simp [d,links])
  unfold bill
  rw [← Finset.sum_sdiff sub,add_comm]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _v ∈ t, allowanceAt d.card :=
        Finset.sum_le_sum (fun y hy => allowance_anti (least _ (sub hy)))
      _ = (d.card + 1) * allowanceAt d.card := by rw [Finset.sum_const,size,smul_eq_mul]
      _ ≤ 51 := block_price _
  apply Finset.sum_le_sum
  intro y _
  apply allowance_anti
  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)

omit [Fintype W] [G.LocallyFinite] in
theorem pack (G : SimpleGraph W) (s : Finset W) :
    ∃ t ⊆ s, Separate G t ∧ bill G s ≤ 51 * t.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,Finset.Subset.refl _,by simp [Separate],by simp [bill]⟩
    obtain ⟨x,hx,least⟩ := Finset.exists_min_image s (fun v => (links G s v).card) hs
    let r := s \ insert x (links G s x)
    have away (y) (hy : y ∈ r) : x ≠ y ∧ ¬ G.Adj x y := by
      obtain ⟨mem,h⟩ := Finset.mem_sdiff.mp hy
      exact ⟨fun eq => h (Finset.mem_insert.mpr (Or.inl eq.symm)),
        fun a => h (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨mem,a⟩)))⟩
    have sub : r ⊆ s := Finset.sdiff_subset
    have miss : x ∉ r := fun h => (away x h).1 rfl
    obtain ⟨t,tiny,free,bound⟩ := ih r ⟨sub,fun h => miss (h hx)⟩
    refine ⟨insert x t, Finset.insert_subset hx (tiny.trans sub),?_,?_⟩
    · intro a ma b mb
      rcases Finset.mem_insert.mp ma with rfl|ha <;>
        rcases Finset.mem_insert.mp mb with rfl|hb
      · simp
      · exact (away _ (tiny hb)).2
      · exact fun edge => (away _ (tiny ha)).2 edge.symm
      exact free _ ha _ hb
    · rw [Finset.card_insert_of_notMem (fun h => miss (tiny h)),Nat.mul_add,Nat.mul_one,add_comm]
      exact (remove_block (G := G) hx least).trans (Nat.add_le_add_left bound 51)

end
end FourColor.Augment.Local.Straight.Surround
