import Mettapedia.Combinatorics.PolymerGas.CoverRestoration

/-!
# Joining tours through overlapping supports

An excursion visits a set of specified sites and can additionally visit
any finite list of contact sites at bounded extra cost per site.
Excursions through overlapping supports can be joined while reserving
this flexibility for later contacts. The final closed walk can be
shortened to a cycle through just the specified sites.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.Restoration

variable {X : Type*} {d : X → X → ℝ} {x y z : X} {l k : List X}

/-- Path from x through a list to the indicated endpoint. -/
def via (d : X → X → ℝ) (x : X) : List X → X → ℝ
  | [], z => d x z
  | y :: l, z => d x y + via d y l z

lemma via_triangle (ht : ∀ i j k, d i k ≤ d i j + d j k) (x y : X) (l : List X) (z : X) :
    via d x l z ≤ d x y + via d y l z := by
  cases l with
  | nil => exact ht x y z
  | cons u l =>
    simp only [via, ← add_assoc]
    exact add_le_add_left (ht _ _ _) _

lemma via_join (x : X) (k : List X) (y : X) (l : List X) (z : X) :
    via d x (k ++ y :: l) z = via d x k y + via d y l z := by
  induction k generalizing x with
  | nil => simp [via]
  | cons u k ih => simp only [List.cons_append, via, ih, add_assoc]

lemma via_insert (d : X → X → ℝ) (x z : X) (k : List X) (hy : y ∈ l) :
    ∃ p : List X, p.toFinset = l.toFinset ∪ k.toFinset ∧
       via d x p z = via d x l z + via d y k y := by
  induction l generalizing x with
  | nil => simp at hy
  | cons u l ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · refine ⟨y :: (k ++ y :: l), ?_, ?_⟩
      · ext; simp; tauto
      rw [via, via_join, via]
      ring
    obtain ⟨p,hp,he⟩ := ih u hy'
    refine ⟨u :: p, ?_, ?_⟩
    · simp [hp]
    rw [via, via, he, add_assoc]

lemma shortcut (ht : ∀ i j k, d i k ≤ d i j + d j k) (x z : X)
    {A : Finset X} (h : A ⊆ l.toFinset) :
    ∃ p : List X, p.toFinset = A ∧ p.Nodup ∧ via d x p z ≤ via d x l z := by
  induction l generalizing A x with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at h
    exact ⟨[],by simpa using h.symm, by simp, le_rfl⟩
  | cons u l ih =>
    have hu : A.erase u ⊆ l.toFinset := by
      intro i hi
      have hh := h (mem_erase.mp hi).2
      rw [List.toFinset_cons] at hh
      exact (mem_insert.mp hh).resolve_left (mem_erase.mp hi).1
    by_cases hm : u ∈ A
    · obtain ⟨p,hp,hn,he⟩ := ih u hu
      refine ⟨u :: p, ?_, List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
      · rw [List.toFinset_cons, hp, insert_erase hm]
      · rw [← List.mem_toFinset, hp]
        exact notMem_erase _ _
      · rw [via, via]
        exact add_le_add_right he _
    rw [erase_eq_of_notMem hm] at hu
    obtain ⟨p,hp,hn,he⟩ := ih x hu
    exact ⟨p,hp,hn,he.trans (via_triangle ht x u l z)⟩

lemma lengthAt_list (d : X → X → ℝ) (l : List X) (x z : X) :
    lengthAt d (fun i => (x :: l).getD i z) (x :: l).length = via d x l z := by
  induction l generalizing x with
  | nil => simp [lengthAt,List.getD,via]
  | cons u l ih =>
    simp only [lengthAt] at *
    rw [List.length_cons, sum_range_succ']
    rw [add_comm, via]
    congr 1
    simpa only [List.getD_cons_succ] using ih u

variable {S Y A : Finset X} {R B K L : ℝ}

/-- Closing a walk by repeating its start cannot avoid the lower cost
of a cycle through the low-level sites it visits. -/
theorem visit_price (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hx : x ∈ S) (hs : S ⊆ A) (hv : S ⊆ l.toFinset)
    (hl : ∀ y ∈ S, level d L A y < S.card) :
    S.card * L < via d x l x := by
  obtain ⟨p,hp,hn,he⟩ := shortcut ht x x ((erase_subset x S).trans hv)
  have hc : (x :: p).toFinset = S := by rw [List.toFinset_cons, hp, insert_erase hx]
  have hnd : (x :: p).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,hn⟩
    rw [← List.mem_toFinset, hp]
    exact notMem_erase _ _
  have hn' : S.card = (x :: p).length :=
    hc ▸ List.toFinset_card_of_nodup hnd
  let f := fun i => (x :: p).getD i x
  have hf (i : ℕ) (hi : i < S.card) : f i = (x :: p)[i]'(hn' ▸ hi) := by
    rw [hn'] at hi
    simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have hi (i : ℕ) (hh : i < S.card) : f i ∈ S := by
    rw [hf i hh]
    exact (show (x :: p).toFinset ⊆ S by rw [hc]) (List.mem_toFinset.mpr (List.getElem_mem _))
  have hr : f S.card = f 0 := by
    simp [f,hn',List.getD_eq_getElem?_getD]
  refine lt_of_lt_of_le ?_ he
  rw [← lengthAt_list, ← hn']
  refine cycle_cost (A := A) (p := f) (card_pos.mpr ⟨_,hx⟩)
    (fun i hh => hs (hi i hh)) ?_ hr (fun i hh => hl _ (hi _ hh))
  intro i h₁ j h₂ e
  rw [hf _ h₁, hf _ h₂] at e
  exact hnd.getElem_inj_iff.mp e

/-- An orbit based at x visiting all of S, with a reserve for any
additional contacts requested in Y. -/
def Excursion (d : X → X → ℝ) (x : X) (S Y : Finset X) (R B : ℝ) :=
  ∀ I ⊆ Y, ∃ l : List X, S ∪ I ⊆ l.toFinset ∧ via d x l x ≤ B + R*I.card

theorem Excursion.join {U Z : Finset X} (h : Excursion d x S Y R B)
    (g : Excursion d y U Z R K) (hy : y ∈ Y) (hr : 0 ≤ R) :
    Excursion d x (S ∪ U) (Y ∪ Z) R (B + K + R) := by
  intro I hI
  obtain ⟨l,hl,hb⟩ := h (insert y (I ∩ Y)) (insert_subset hy inter_subset_right)
  have hz : I \ Y ⊆ Z := fun i hi =>
    (mem_union.mp (hI (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  obtain ⟨k,hk,hc⟩ := g (I \ Y) hz
  have hym : y ∈ l := List.mem_toFinset.mp (hl (mem_union_right _ (mem_insert_self _ _)))
  obtain ⟨p,hp,he⟩ := via_insert d x x k hym
  refine ⟨p,?_,?_⟩
  · rw [hp]
    intro i hi
    rcases mem_union.mp hi with h'|h'
    · rcases mem_union.mp h' with hi'|hi'
      · exact mem_union_left _ (hl (mem_union_left _ hi'))
      exact mem_union_right _ (hk (mem_union_left _ hi'))
    by_cases hm : i ∈ Y
    · exact mem_union_left _ (hl (mem_union_right _ (mem_insert_of_mem
        (mem_inter.mpr ⟨h',hm⟩))))
    exact mem_union_right _ (hk (mem_union_right _ (mem_sdiff.mpr ⟨h',hm⟩)))
  rw [he]
  have hh : ((insert y (I ∩ Y)).card : ℝ) + (I \ Y).card ≤ (I.card : ℝ)+1 := by
    exact_mod_cast (show (insert y (I ∩ Y)).card + (I \ Y).card ≤ I.card+1 by
      have := card_insert_le y (I ∩ Y)
      have := card_inter_add_card_sdiff I Y
      omega)
  nlinarith only [hb,hc,mul_le_mul_of_nonneg_left hh hr]

theorem Excursion.price (h : Excursion d x S Y R B)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hx : x ∈ S) (hs : S ⊆ A) (hl : ∀ y ∈ S, level d L A y < S.card) :
    S.card * L < B := by
  obtain ⟨l,hl',hb⟩ := h ∅ (empty_subset _)
  rw [union_empty] at hl'
  exact (visit_price ht hx hs hl' hl).trans_le (by simpa using hb)

end Mettapedia.Combinatorics.PolymerGas.Restoration
