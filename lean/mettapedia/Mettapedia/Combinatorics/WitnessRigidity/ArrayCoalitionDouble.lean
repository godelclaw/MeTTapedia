import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionContacts

/-!
# Two doubled contacts determine the curve through their overlap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]

variable {x y : I} {b : Bool}


structure Double (V : Finset (Finset I)) (i x y : I) (d : ℕ) (b : Bool) : Prop where
  left : i ≠ x
  right : i ≠ y
  diff : x ≠ y
  self : joint V i i = d
  counts : ∀ j, i ≠ j → joint V i j = if j = x ∨ j = y then 2 else 1
  overlap : joined V i x y = if b then 4 else 3

theorem Double.two (h : Double V i x y d b) : multiple V i = {x,y} := by
  ext j
  rw [multiple,mem_filter,mem_insert,mem_singleton]
  by_cases hn : i = j
  · subst j
    have hz : contact V i i = ∅ := by simp [contact,affected,rivals]
    simp [hz,h.left,h.right]
  rw [contact_joint _ hn,h.counts j hn]
  split <;> simp_all

def curve (b : Bool) (d t : ℕ) := d-t-min t (if b then 2 else 1)

theorem Double.profile (h : Double V i x y d b) (hi : ({i} : Finset I) ∉ V) (t : ℕ) :
    visible V i t = curve b d t := by
  obtain ⟨⟨F,hF,hc,he⟩,hu⟩ := private_min hi t
  rw [h.two] at hF
  have ha (j) (hj : j = x ∨ j = y) : (contact V i j).card = 2 := by
    have hn : i ≠ j := by rcases hj with rfl|rfl; exact h.left; exact h.right
    rw [contact_joint V hn,h.counts _ hn,ite_eq_left hj]
  have hw := (weight_joint V i).trans h.self
  have h₁ (j) (hj : j = x ∨ j = y) : response V i t {j} = d-2-(t-1) := by
    rw [response,hw,singleton_biUnion,ha j hj,card_singleton]
  have h₂ : response V i t {x,y} = d-(if b then 4 else 3)-(t-2) := by
    rw [response,hw,pair_joint V h.left h.right,h.overlap,card_pair h.diff]
  apply le_antisymm
  · rcases t with _|t
    · simp [no_budget,curve,hw]
    rcases t with _|t
    · have hh := hu {x} (by simp)
      rw [h₁ x (.inl rfl)] at hh
      cases b <;> simp [curve] <;> omega
    have hh := hu {x,y} (by rw [card_pair h.diff]; omega)
    rw [h₂] at hh
    cases b <;> simp [curve] at hh ⊢ <;> omega
  rw [he]
  by_cases hxy : F = {x,y}
  · rw [hxy,card_pair h.diff] at hc
    rw [hxy,h₂]
    cases b <;> simp [curve] <;> omega
  have ht := card_lt_card (show F ⊂ {x,y} from ⟨hF,fun h' => hxy (Subset.antisymm hF h')⟩)
  rw [card_pair h.diff] at ht
  rcases Nat.eq_zero_or_pos F.card with h0|hp
  · rw [card_eq_zero.mp h0]
    simp [response,hw,curve]
  obtain ⟨j,rfl⟩ := card_eq_one.mp (by omega : F.card = 1)
  have hj : j = x ∨ j = y := by simpa using hF
  rw [h₁ j hj]
  cases b <;> simp [curve] <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
