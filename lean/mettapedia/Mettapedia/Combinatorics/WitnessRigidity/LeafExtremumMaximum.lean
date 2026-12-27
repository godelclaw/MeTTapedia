import Mettapedia.Combinatorics.WitnessRigidity.LeafExtremumSmall

/-!
# Sharp ratios at every attainable size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness TwoPrice MenuForce
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable {n : ℕ}

def Maximum (n : ℕ) (f : Graph → ℕ) (m : ℕ) :=
  (∀ g : Model n, 0 < f g.graph ∧ 8 * g.graph.count ≤ m * f g.graph) ∧
  ∃ g : Model n, 8 * g.graph.count = m * f g.graph

theorem decompose (n : ℕ) (ne : n ≠ 1) :
    ∃ k u, n = 3*k + 2*u ∧ u ≤ 2 := by
  by_cases a : n%3 = 0
  · exact ⟨n/3,0,by omega,by decide⟩
  by_cases b : n%3 = 2
  · exact ⟨n/3,1,by omega,by decide⟩
  exact ⟨n/3-1,2,by omega,by decide⟩

theorem width_max (n : ℕ) (ne : n ≠ 1) (L : Type*) [LinearOrder L] [Nontrivial L] :
    Maximum n (fun G => best L G.relation univ) (H n) := by
  constructor
  · intro g
    have le := ordered_ratio g.sym g.irr g.marking g.full L
    rw [g.size] at le
    have pos := g.live
    exact ⟨Nat.pos_of_mul_pos_left (lt_of_lt_of_le
      (Nat.mul_pos (by decide : 0 < 8) pos) le),le⟩
  obtain ⟨k,u,rfl,small⟩ := decompose n ne
  let g := Fan.model k u
  have eq := (ordered g.sym g.irr g.marking g.full L).mpr (Fan.shape k u small)
  rw [g.size] at eq
  exact ⟨g,eq⟩

theorem attained (n : ℕ) (ne : n ≠ 1) (K : Type*) [Field K]
    (good : (2:K) = 0 ∨ (n ≠ 2 ∧ n ≠ 4)) :
    ∃ g : Model n, 8 * g.graph.count = H n * g.graph.cost K := by
  obtain ⟨k,u,rfl,small⟩ := decompose n ne
  let g := Fan.model k u
  have ok : (2:K) = 0 ∨ Reaches g.E g.A := by
    rcases good with two | other
    · exact .inl two
    exact .inr (Fan.reach k u (by omega))
  have eq := (fields g.sym g.irr g.marking g.full K).mpr ⟨Fan.shape k u small,ok⟩
  rw [g.size] at eq
  exact ⟨g,eq⟩

noncomputable def fieldNumerator (K : Type*) [Field K] (n : ℕ) :=
  if (2:K) = 0 ∨ (n ≠ 2 ∧ n ≠ 4) then H n else 4*n

theorem rank_max (n : ℕ) (ne : n ≠ 1) (K : Type*) [Field K] :
    Maximum n (fun G => G.cost K) (fieldNumerator K n) := by
  unfold fieldNumerator
  split
  · next good =>
      refine ⟨fun g => ⟨g.graph.positive K g.live,?_⟩,attained n ne K good⟩
      have le := rank_ratio g.sym g.irr g.marking g.full K
      rw [g.size] at le
      exact le
  next bad =>
    have two : (2:K) ≠ 0 := fun h => bad (.inl h)
    have tiny : n = 2 ∨ n = 4 := by
      by_contra! h
      exact bad (.inr h)
    exact ⟨fun g => ⟨g.graph.positive K g.live,small_bound g two tiny⟩,small_exact two tiny⟩

end Mettapedia.Combinatorics.WitnessRigidity.LeafExtremum
