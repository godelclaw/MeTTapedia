import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find

/-!
# Choosing a comparison to contract

For every nonempty subfamily, require more sites than sets. Choose a set
in a minimal tight family. Contracting any two of its sites and forgetting
the set preserves this strict Hall condition. This is the forest case
of the independent transversal argument.
-/
namespace FourColor.HexTurn
open Finset
noncomputable section

variable {I A : Type} [DecidableEq I] [DecidableEq A]
  {s t u : Finset I} {w : I → Finset A} {e : I} {a b : A}

def Room (s : Finset I) (w : I → Finset A) :=
  ∀ t ⊆ s, t.Nonempty → t.card < (t.biUnion w).card

private def Tight (t : Finset I) (w : I → Finset A) :=
  t.Nonempty ∧ (t.biUnion w).card = t.card + 1

/-- Two tight families sharing two sites have a tight intersection. -/
private theorem meet (h : Room s w) (ts : t ⊆ s) (us : u ⊆ s)
    (ht : Tight t w) (hu : Tight u w) (ab : a ≠ b)
    (ma : a ∈ t.biUnion w ∩ u.biUnion w) (mb : b ∈ t.biUnion w ∩ u.biUnion w) :
    Tight (t ∩ u) w := by
  have large := h (t ∪ u) (union_subset ts us) (ht.1.mono subset_union_left)
  rw [union_biUnion] at large
  have hi := card_union_add_card_inter t u
  have hj := card_union_add_card_inter (t.biUnion w) (u.biUnion w)
  have eq := ht.2
  have eq' := hu.2
  have lo : 2 ≤ (t.biUnion w ∩ u.biUnion w).card := by
    have sub : ({a,b} : Finset A) ⊆ t.biUnion w ∩ u.biUnion w := by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      exact hc.elim (fun h => h ▸ ma) (fun h => h ▸ mb)
    simpa [ab] using card_le_card sub
  have ne : (t ∩ u).Nonempty := card_pos.mp (by omega)
  have hi' := h _ (Subset.trans inter_subset_left ts) ne
  have le : ((t ∩ u).biUnion w).card ≤ (t.biUnion w ∩ u.biUnion w).card :=
    card_le_card (subset_inter (biUnion_subset_biUnion_of_subset_left w inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left w inter_subset_right))
  exact ⟨ne,by omega⟩

private theorem pivot (h : Room s w) (ne : s.Nonempty) :
    ∃ e ∈ s, ∀ u ⊆ s.erase e, Tight u w →
      ∀ a ∈ w e, ∀ b ∈ w e, a ∈ u.biUnion w → b ∈ u.biUnion w → a = b := by
  classical
  by_cases tight : ∃ n, ∃ t ⊆ s, Tight t w ∧ t.card = n
  · obtain ⟨t,ts,q,r⟩ := Nat.find_spec tight
    obtain ⟨e,he⟩ := q.1
    refine ⟨e,ts he,?_⟩
    intro u us p a ha b hb ha' hb'
    by_contra ab
    have k := meet h ts (us.trans (erase_subset _ _)) q p ab
      (mem_inter.mpr ⟨subset_biUnion_of_mem w he ha,ha'⟩)
      (mem_inter.mpr ⟨subset_biUnion_of_mem w he hb,hb'⟩)
    have bound := Nat.find_min' tight (m := (t ∩ u).card)
      ⟨t ∩ u,Subset.trans inter_subset_left ts,k,rfl⟩
    have lt : (t ∩ u).card < t.card := card_lt_card
      ⟨inter_subset_left,fun sub => (notMem_erase _ _) (us (mem_inter.mp (sub he)).2)⟩
    omega
  obtain ⟨e,he⟩ := ne
  exact ⟨e,he,fun u us k => (tight ⟨_,u,us.trans (erase_subset _ _),k,rfl⟩).elim⟩

def identify (a b x : A) := if x = a then b else x

private theorem identify_both (a b : A) (t : Finset A) :
    t.card ≤ (t.image (identify a b)).card + 1 := by
  have sub : t ⊆ insert a (t.image (identify a b)) := by
    intro x hx
    by_cases h : x = a
    · exact h ▸ mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,ite_eq_right h⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem Room.contract (h : Room s w) (ne : s.Nonempty) :
    ∃ e ∈ s, ∀ a ∈ w e, ∀ b ∈ w e, a ≠ b →
      Room (s.erase e) (fun i => (w i).image (identify a b)) := by
  obtain ⟨e,he,p⟩ := pivot h ne
  refine ⟨e,he,?_⟩
  intro a ha b hb ab u sub hu
  have eq : u.biUnion (fun i => (w i).image (identify a b)) =
      (u.biUnion w).image (identify a b) := by
    ext x
    simp only [mem_biUnion,mem_image]
    grind
  rw [eq]
  have lt := h _ (sub.trans (erase_subset _ _)) hu
  by_cases k : (u.biUnion w).card = u.card + 1
  · have inj : Set.InjOn (identify a b) (u.biUnion w) := by
      have anti := p _ sub ⟨hu,k⟩ a ha b hb
      intro x hx y hy d
      simp only [mem_coe] at hx hy
      unfold identify at d
      split at d <;> split at d <;> grind
    rwa [card_image_iff.mpr inj]
  have := identify_both a b (u.biUnion w)
  omega

end
end FourColor.HexTurn
