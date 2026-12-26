import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportChoice

/-!
# Adaptive reads versus a fixed list

Here the unknown menu really can be any subset. In the richest interface
a single hit test decides feasibility. Extracting a witness or reporting
absence needs exactly n reads on a fixed list, but only the least k with
n < 2^k adaptively. Only the number of reads is charged.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset Disclosure
open scoped Classical
variable {W I V : Type*} {A : I → Finset W} {a s d t : Finset W} {k : ℕ}

def Searches (A : I → Finset W) (t a : Finset W) (k : ℕ) :=
  ∃ p : Strategy I (Option W), Extracts A t a (fun g => (p.run g).2) ∧
    ∀ s ⊆ t, (p.run (answer A s)).1.length ≤ k

/-- Count outputs attainable within the read budget. A branch longer
than the budget need not count toward this bound. -/
theorem output_bound (p : Strategy I V) (k : ℕ) :
    ∃ b : Finset V, b.card ≤ 2^k ∧
      ∀ g, (p.run g).1.length ≤ k → (p.run g).2 ∈ b := by
  induction k generalizing p with
  | zero =>
    cases p with
    | stop v => exact ⟨{v}, by simp, fun _ _ => mem_singleton_self _⟩
    | ask i next => exact ⟨∅, by simp, fun _ h => by simp [Strategy.run] at h⟩
  | succ k ih =>
    cases p with
    | stop v => exact ⟨{v}, by rw [card_singleton]; exact Nat.two_pow_pos _,
        fun _ _ => mem_singleton_self _⟩
    | ask i next =>
      obtain ⟨l, hl, ok⟩ := ih (next false)
      obtain ⟨r, hr, yes⟩ := ih (next true)
      refine ⟨l ∪ r, ?_, fun g h => ?_⟩
      · rw [pow_succ, Nat.mul_two]
        exact (card_union_le _ _).trans (Nat.add_le_add hl hr)
      · simp only [Strategy.run, List.length_cons, Nat.succ_le_succ_iff] at h ⊢
        cases e : g i with
        | false => rw [e] at h; exact mem_union_left _ (ok g h)
        | true => rw [e] at h; exact mem_union_right _ (yes g h)

theorem Searches.lower (ha : a ⊆ t) (h : Searches A t a k) : a.card < 2^k := by
  obtain ⟨p, ok, cost⟩ := h
  obtain ⟨b, hb, all⟩ := output_bound p k
  have sub : insert none (a.image some) ⊆ b := by
    intro o ho
    rcases mem_insert.mp ho with rfl | ho
    · have e := ok ∅ (empty_subset _)
      have m := all _ (cost ∅ (empty_subset _))
      change Correct ∅ a (p.run (answer A ∅)).2 at e
      cases eq : (p.run (answer A ∅)).2 with
      | none => rwa [eq] at m
      | some v => simp [eq, Correct] at e
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp ho
      have ht := singleton_subset_iff.mpr (ha hw)
      have e := ok {w} ht
      have m := all _ (cost _ ht)
      change Correct {w} a (p.run (answer A {w})).2 at e
      cases eq : (p.run (answer A {w})).2 with
      | none =>
        rw [eq] at e
        exact False.elim (e ⟨w, mem_singleton_self _, hw⟩)
      | some v =>
        rw [eq] at e m
        rwa [mem_singleton.mp e.1] at m
  have bound := (card_le_card sub).trans hb
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective W)] at bound
  exact bound

/-- Any target subset is available as one old test. -/
def AllSubsets (A : I → Finset W) (a : Finset W) :=
  ∀ d ⊆ a, ∃ i, A i = d

def Returns (s d : Finset W) (fallback o : Option W) :=
  (∃ w ∈ s, w ∈ d ∧ o = some w) ∨ (¬ Hit s d ∧ o = fallback)

/-- Upon a positive reply, set one element aside. If all the other elements
of the queried subset are absent, this element is guaranteed to work. -/
theorem balanced_queries (full : AllSubsets A a) (hd : d ⊆ a) (size : d.card < 2^k)
    (fallback : Option W) :
    ∃ p : Strategy I (Option W), ∀ s, (p.run (answer A s)).1.length ≤ k ∧
      Returns s d fallback (p.run (answer A s)).2 := by
  induction k generalizing d fallback with
  | zero =>
    have e : d = ∅ := card_eq_zero.mp (by simpa using size)
    subst d
    exact ⟨.stop fallback, fun s => ⟨le_rfl, .inr ⟨by simp [Hit], rfl⟩⟩⟩
  | succ k ih =>
    by_cases small : d.card < 2^k
    · obtain ⟨p, h⟩ := ih hd small fallback
      exact ⟨p, fun s => ⟨(h s).1.trans (Nat.le_succ k), (h s).2⟩⟩
    obtain ⟨b, sub, card⟩ := exists_subset_card_eq (le_of_not_gt small)
    obtain ⟨i, test⟩ := full _ (sub.trans hd)
    have pos : 0 < 2^k := Nat.two_pow_pos _
    obtain ⟨w, hw⟩ := card_pos.mp (card.symm ▸ pos : 0 < b.card)
    obtain ⟨yes, hy⟩ := ih ((erase_subset w b).trans (sub.trans hd))
      (by rw [card_erase_of_mem hw, card]; omega) (some w)
    obtain ⟨no, hn⟩ := ih (sdiff_subset (s := d) (t := b) |>.trans hd)
      (by rw [card_sdiff_of_subset sub, card]; rw [pow_succ] at size; omega) fallback
    refine ⟨.ask i fun reply => if reply then yes else no, fun s => ?_⟩
    simp only [Strategy.run, List.length_cons, Nat.succ_le_succ_iff]
    split
    · rename_i e
      have hit : Hit s b := test ▸ (answer_iff.mp e)
      refine ⟨(hy s).1, .inl ?_⟩
      rcases (hy s).2 with ⟨v, hv, he, eq⟩ | ⟨miss, eq⟩
      · exact ⟨v, hv, sub (mem_erase.mp he).2, eq⟩
      · obtain ⟨v, hv, he⟩ := hit
        have ew : v = w := by
          by_contra ne
          exact miss ⟨v, hv, mem_erase.mpr ⟨ne, he⟩⟩
        exact ⟨w, ew ▸ hv, sub hw, eq⟩
    · rename_i e
      have miss : ¬ Hit s b := fun h => e (answer_iff.mpr (test.symm ▸ h))
      refine ⟨(hn s).1, ?_⟩
      rcases (hn s).2 with ⟨v, hv, he, eq⟩ | ⟨miss', eq⟩
      · exact .inl ⟨v, hv, (mem_sdiff.mp he).1, eq⟩
      · refine .inr ⟨?_, eq⟩
        rintro ⟨v, hv, he⟩
        exact miss' ⟨v, hv, mem_sdiff.mpr ⟨he, fun hb => miss ⟨v, hv, hb⟩⟩⟩

theorem adaptive_iff (full : AllSubsets A a) (ha : a ⊆ t) :
    Searches A t a k ↔ a.card < 2^k := by
  refine ⟨Searches.lower ha, fun size => ?_⟩
  obtain ⟨p, h⟩ := balanced_queries full (Subset.refl _) size none
  refine ⟨p, fun s _ => ?_, fun s _ => (h s).1⟩
  change Correct s a (p.run (answer A s)).2
  rcases (h s).2 with ⟨v, hv, he, eq⟩ | ⟨miss, eq⟩
  · rw [eq]; exact ⟨hv, he⟩
  · rw [eq]; exact miss

theorem AllSubsets.empty_core (h : AllSubsets A a) : core (Inside A a) a = ∅ := by
  apply core_empty_iff.mpr
  intro d hd stop
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨i, e⟩ := h _ (singleton_subset_iff.mpr (hd hw))
  have mem : Inside A a w i := by
    rw [Inside, e]
    exact ⟨mem_singleton_self _, singleton_subset_iff.mpr (hd hw)⟩
  obtain ⟨v, _, hvi, ne⟩ := stopping_iff.mp stop w hw i mem
  exact ne (mem_singleton.mp (e ▸ hvi.1 : v ∈ ({w} : Finset W)))

end Mettapedia.Combinatorics.WitnessRigidity.Priced
