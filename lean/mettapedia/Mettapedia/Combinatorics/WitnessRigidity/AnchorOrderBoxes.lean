import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPentagons

/-!
# Four incidences per word in a family of ninety-eight sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

abbrev Pair := Letter × Letter
abbrev Copy := Bool × Bool
abbrev Box := Bool × ((Point × Point) ⊕ (Copy × Option Point))

theorem box_card : Fintype.card Box = 98 := by
  simp [Box,Point,Copy]

def start (x : Letter) (b : Bool) : Point :=
  if b then x.2 - step x.1 else x.2

def off (p q : Point) : Option Point :=
  if p = q then none
  else if q = p+2 ∨ q = p+4 then some p else some (p-1)

def pick (x : Pair) (b : Copy) : Box :=
  (x.1.1, if x.1.1 = x.2.1 then .inl (start x.1 b.1,start x.2 b.2)
          else .inr (b,if x.1.1 then off x.2.2 x.1.2 else off x.1.2 x.2.2))

def shape : Box → Bool ⊕ Pair
  | (h,.inl (p,q)) => .inr ((h,p),(h,q))
  | (h,.inr (_,none)) => .inl h
  | (false,.inr (_,some p)) => .inr ((false,p),(true,p+2))
  | (true,.inr (_,some p)) => .inr ((true,p+2),(false,p))

def inside (s x : Letter) : Bool := x == s || x == next s

def covers (x : Pair) : Bool ⊕ Pair → Bool
  | .inl h => x.1.1 == h && x.2.1 == !h && x.1.2 == x.2.2
  | .inr s => inside s.1 x.1 && inside s.2 x.2

set_option maxHeartbeats 2000000 in
theorem fit : ∀ (x : Pair) (b : Copy), covers x (shape (pick x b)) = true := by
  decide +kernel

theorem start_inj : ∀ (x : Letter) (a b : Bool), start x a = start x b → a = b := by
  decide +kernel

theorem pick_inj (x : Pair) : Function.Injective (pick x) := by
  intro u v he
  have hh := congrArg Prod.snd he
  by_cases h : x.1.1 = x.2.1
  · simp only [pick,h,ite_true,Sum.inl.injEq,Prod.mk.injEq] at hh
    exact Prod.ext (start_inj x.1 _ _ hh.1) (start_inj x.2 _ _ hh.2)
  simpa [pick,h] using hh

def memberships (x : Pair) := univ.image (pick x)

theorem four (x : Pair) : (memberships x).card = 4 := by
  rw [memberships,card_image_of_injective _ (pick_inj x)]
  simp [Copy]

theorem contained {x : Pair} {k} (h : k ∈ memberships x) : covers x (shape k) = true := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp h
  exact fit x b

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
