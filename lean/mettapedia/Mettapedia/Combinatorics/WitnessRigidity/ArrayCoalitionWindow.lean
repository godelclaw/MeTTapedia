import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionGrid

/-!
# The three local switches needed to read a private bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {i j x y z : Site} {T : Block} {b : Bool} {c : Site → Bool}


def minus (b : Bool) : Block := if b then {0,70,7,51} else {0,70,1,60}
def plus (b : Bool) : Block := if b then {0,1,16,54} else {0,70,1,60}

def west (a b : Bool) : Batch := {minus b, move (-1) (plus a)}
def east (b d : Bool) : Batch := {plus b, move 1 (minus d)}

theorem start_minus (b : Bool) : minus b ∈ starter b ∧ (0 : Site) ∈ minus b ∧ -1 ∈ minus b := by
  cases b <;> decide +kernel

theorem start_plus (b : Bool) : plus b ∈ starter b ∧ (0 : Site) ∈ plus b ∧ 1 ∈ plus b := by
  cases b <;> decide +kernel

theorem exact_local : ∀ a b d : Bool, (west a b).card = 2 ∧ (east b d).card = 2 ∧
    (west a b ∪ east b d).card = if b then 4 else 3 := by decide +kernel

theorem west_shows (c : Site → Bool) (i : Site) :
    Shows (switched c) i (i+ -1) ((west (c (i+ -1)) (c i)).image (move i)) := by
  constructor
  · rw [card_image_of_injective _ (move_inj _)]
    exact (exact_local _ _ false).1
  intro T ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  simp only [west,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · obtain ⟨hm,hz,ho⟩ := start_minus (c i)
    refine ⟨member _ _ hm,in_move.mpr ?_,in_move.mpr ?_⟩
    · rwa [sub_self]
    rwa [add_sub_cancel_left]
  rw [moves]
  obtain ⟨hm,hz,ho⟩ := start_plus (c (i+ -1))
  refine ⟨member _ _ hm,in_move.mpr ?_,in_move.mpr ?_⟩
  · rwa [show i-(i+ -1) = 1 by abel]
  rwa [sub_self]

theorem east_shows (c : Site → Bool) (i : Site) :
    Shows (switched c) i (i+1) ((east (c i) (c (i+1))).image (move i)) := by
  constructor
  · rw [card_image_of_injective _ (move_inj _)]
    exact (exact_local false _ _).2.1
  intro T ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  simp only [east,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · obtain ⟨hm,hz,ho⟩ := start_plus (c i)
    refine ⟨member _ _ hm,in_move.mpr ?_,in_move.mpr ?_⟩
    · rwa [sub_self]
    rwa [add_sub_cancel_left]
  rw [moves]
  obtain ⟨hm,hz,ho⟩ := start_minus (c (i+1))
  refine ⟨member _ _ hm,in_move.mpr ?_,in_move.mpr ?_⟩
  · rwa [show i-(i+1) = -1 by abel]
  rwa [sub_self]

theorem independent (c : Site → Bool) :
    Regular (switched c) 24 (fun i => i+ -1) (fun i => i+1) c := by
  refine ⟨full_rows c,by simp,by decide,fun i => ?_⟩
  refine (optimal c).certify ?_ ?_ ?_ (west_shows c i) (east_shows c i) ?_
  · exact fun he => (by decide : (0 : Site) ≠ -1)
      (add_left_cancel (show i+0 = i+ -1 by rw [add_zero]; exact he))
  · exact fun he => (by decide : (0 : Site) ≠ 1)
      (add_left_cancel (show i+0 = i+1 by rw [add_zero]; exact he))
  · exact fun he => (by decide : (-1 : Site) ≠ 1) (add_left_cancel he)
  rw [← image_union,card_image_of_injective _ (move_inj _)]
  exact (exact_local _ _ _).2.2

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
