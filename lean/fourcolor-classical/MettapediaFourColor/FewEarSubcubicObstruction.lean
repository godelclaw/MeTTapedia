import MettapediaFourColor.SubcubicRimColouring
import MettapediaFourColor.MixedDiamondControlGeometry
import Mathlib.Tactic

/-!
# An actual two-ear child defeats independent subcubic packing

The 25 retained vertices are exactly the first 25 labels of the saved
two-ear sphere. A deleted set must avoid every adjacent pair. At any
retained noncore vertex it must meet every four distinct noncore neighbours,
or the remaining degree exceeds three. These two necessities contradict
each other on a small set of actual adjacencies of this child.
-/

namespace FourColor.FewEarSubcubicObstruction

open SimpleGraph SubcubicRimColouring

abbrev V := Fin 25

private def old (v : V) : MixedDiamondControlSource.V := ⟨v.val,by omega⟩

def child : SimpleGraph V where
  Adj u v := MixedDiamondControlSource.graph.Adj (old u) (old v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => MixedDiamondControlSource.graph.irrefl h⟩

instance : DecidableRel child.Adj := fun a b =>
  inferInstanceAs (Decidable (MixedDiamondControlSource.graph.Adj (old a) (old b)))

noncomputable section
attribute [local instance] Classical.propDecidable

variable (S : Finset V)

private theorem must_hit
    (degrees : ∀ x : Retained 0 S, (exterior child 0 S).degree x ≤ 3) (v a b d e : V)
    (centre : v ≠ 0) (different : Function.Injective (![a,b,d,e] : Fin 4 → V))
    (near : ∀ i : Fin 4, (![a,b,d,e] : Fin 4 → V) i ≠ 0 ∧
      child.Adj v ((![a,b,d,e] : Fin 4 → V) i)) :
    v ∈ S ∨ a ∈ S ∨ b ∈ S ∨ d ∈ S ∨ e ∈ S := by
  by_contra h
  push Not at h
  let G := exterior child 0 S
  let x : Retained 0 S := ⟨v,h.1,centre⟩
  let w : Fin 4 → V := ![a,b,d,e]
  have kept (i : Fin 4) : w i ∉ S := by
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  let neighbours (i : Fin 4) : G.neighborSet x :=
    ⟨⟨w i,kept i,(near i).1⟩,(near i).2⟩
  have inj : Function.Injective neighbours := fun i j eq =>
    different (congrArg (fun y : G.neighborSet x => y.val.val) eq)
  have size := Fintype.card_le_of_injective neighbours inj
  simp only [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] at size
  have small := degrees x
  change G.degree x ≤ 3 at small
  omega

theorem no_packing (independent : ∀ u ∈ S, ∀ v ∈ S, ¬ child.Adj u v)
    (degrees : ∀ x : Retained 0 S, (exterior child 0 S).degree x ≤ 3) : False := by
  have nonAdjacentChoices (u v : V) (edge : child.Adj u v) : u ∉ S ∨ v ∉ S := by
    by_cases h : u ∈ S
    · exact Or.inr (fun hv => independent u h v hv edge)
    · exact Or.inl h
  have edge0 := nonAdjacentChoices 5 6 (by decide +kernel)
  have edge1 := nonAdjacentChoices 6 16 (by decide +kernel)
  have edge2 := nonAdjacentChoices 7 18 (by decide +kernel)
  have edge3 := nonAdjacentChoices 7 19 (by decide +kernel)
  have edge4 := nonAdjacentChoices 8 20 (by decide +kernel)
  have edge5 := nonAdjacentChoices 12 24 (by decide +kernel)
  have edge6 := nonAdjacentChoices 13 23 (by decide +kernel)
  have edge7 := nonAdjacentChoices 13 15 (by decide +kernel)
  have edge8 := nonAdjacentChoices 14 22 (by decide +kernel)
  have edge9 := nonAdjacentChoices 14 21 (by decide +kernel)
  have edge10 := nonAdjacentChoices 14 15 (by decide +kernel)
  have edge11 := nonAdjacentChoices 14 23 (by decide +kernel)
  have edge12 := nonAdjacentChoices 15 21 (by decide +kernel)
  have edge13 := nonAdjacentChoices 16 17 (by decide +kernel)
  have edge14 := nonAdjacentChoices 16 21 (by decide +kernel)
  have edge15 := nonAdjacentChoices 17 18 (by decide +kernel)
  have edge16 := nonAdjacentChoices 17 21 (by decide +kernel)
  have edge17 := nonAdjacentChoices 18 19 (by decide +kernel)
  have edge18 := nonAdjacentChoices 18 21 (by decide +kernel)
  have edge19 := nonAdjacentChoices 18 22 (by decide +kernel)
  have edge20 := nonAdjacentChoices 19 20 (by decide +kernel)
  have edge21 := nonAdjacentChoices 20 22 (by decide +kernel)
  have edge22 := nonAdjacentChoices 20 23 (by decide +kernel)
  have edge23 := nonAdjacentChoices 21 22 (by decide +kernel)
  have edge24 := nonAdjacentChoices 22 23 (by decide +kernel)
  have needs25 := must_hit S degrees 7 6 8 17 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs26 := must_hit S degrees 15 5 13 14 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs27 := must_hit S degrees 17 6 7 16 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs28 := must_hit S degrees 21 14 15 16 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs29 := must_hit S degrees 21 14 15 17 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs30 := must_hit S degrees 21 15 16 17 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs31 := must_hit S degrees 22 14 18 19 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs32 := must_hit S degrees 22 14 18 19 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs33 := must_hit S degrees 22 14 18 20 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs34 := must_hit S degrees 22 14 19 20 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs35 := must_hit S degrees 22 18 19 21 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs36 := must_hit S degrees 22 18 20 21 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs37 := must_hit S degrees 22 19 20 21 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs38 := must_hit S degrees 23 12 13 14 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs39 := must_hit S degrees 23 12 13 14 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs40 := must_hit S degrees 23 12 14 20 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs41 := must_hit S degrees 23 13 14 20 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs42 := must_hit S degrees 23 13 14 22 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have needs43 := must_hit S degrees 23 14 20 22 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  clear independent degrees nonAdjacentChoices
  grind (splits := 16)

end
end FourColor.FewEarSubcubicObstruction
