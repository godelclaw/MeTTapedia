import Mettapedia.Combinatorics.WitnessRigidity.ListObstructionCombine

/-!
# Rigidity precludes fixed colours and forced identifications
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {x y z : V → Colour} {a b c d : Colour}

variable [Fintype V] (full : Exact E univ)

include full

theorem two : Bipartite E := by
  obtain ⟨y,hy⟩ := full.live fun _ => 2
  exact ⟨y,(test_univ _ _).mp hy⟩

theorem same (x z : V → Colour) (eq : ∀ y, Row E x y ↔ Row E z y) : x = z :=
  funext fun i => full.separate x z (by
    intro y
    rw [test_univ,test_univ]
    exact eq y) i (mem_univ i)

theorem clash (fresh : u ∉ p)
    (rule : Ensure E p (fun y => y u ≠ 1 ∧ y u ≠ 2)) : False := by
  obtain ⟨x,hx⟩ := rule
  let f := fun (a : Colour) i => if i = u then a else x i
  have move (a b : Colour) (hb : b = 1 ∨ b = 2) (y) (h : Row E (f a) y) :
      Row E (f b) y := by
    have forced := hx y h.1 (fun i hi => by
      have ne : i ≠ u := fun e => fresh (e ▸ hi)
      simpa [f,ne] using h.2 i)
    refine ⟨h.1,fun i => ?_⟩
    by_cases e : i = u
    · subst i
      rcases hb with rfl | rfl
      · simpa [f] using forced.1
      simpa [f] using forced.2
    simpa [f,e] using h.2 i
  have eq := same full (f 1) (f 2) fun y =>
    ⟨move 1 2 (.inr rfl) y,move 2 1 (.inl rfl) y⟩
  have bad : (1:Colour) = 2 := by simpa [f] using congrFun eq u
  exact absurd bad (by decide)

theorem tied (ne : u ≠ v) (hu : u ∉ p) (hv : v ∉ p)
    (rule : Ensure E p (fun y => y u = y v)) : False := by
  obtain ⟨x,hx⟩ := rule
  let f := fun (a b : Colour) i => if i = u then a else if i = v then b else x i
  have move (a b : Colour) (y) (h : Row E (f a b) y) : Row E (f b a) y := by
    have eq := hx y h.1 (fun i hi => by
      have iu : i ≠ u := fun e => hu (e ▸ hi)
      have iv : i ≠ v := fun e => hv (e ▸ hi)
      simpa [f,iu,iv] using h.2 i)
    refine ⟨h.1,fun i => ?_⟩
    by_cases eu : i = u
    · subst i
      simpa [f,eq,ne.symm] using h.2 v
    by_cases ev : i = v
    · subst i
      simpa [f,eq,ne.symm] using h.2 u
    simpa [f,eu,ev] using h.2 i
  have eq := same full (f 1 2) (f 2 1) fun y => ⟨move 1 2 y,move 2 1 y⟩
  have bad : (1:Colour) = 2 := by simpa [f] using congrFun eq u
  exact absurd bad (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.ListObstruction
