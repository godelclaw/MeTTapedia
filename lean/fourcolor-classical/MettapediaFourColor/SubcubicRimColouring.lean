import MettapediaFourColor.IndependentThreeColourExtension
import Mettapedia.GraphTheory.OrderedBoundaryColouring
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Colouring a retained hub and its subcubic exterior

After independent vertices are removed, the hub sees a bipartite rim in
the retained subcubic graph. An interior seed copies a rim vertex at
their common neighbour. The resulting saved colour closes the last
greedy step, while the hub can take the third colour. One field supplies
all retained colours and the fourth restores every removed vertex.
-/

namespace FourColor.SubcubicRimColouring

open SimpleGraph Mettapedia.GraphTheory

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (core : V) (removed : Finset V)

abbrev Retained := {v : V // v ∉ removed ∧ v ≠ core}
abbrev exterior := G.induce {v | v ∉ removed ∧ v ≠ core}
abbrev keptGraph := G.induce {v | v ∉ removed}

def rim : Set (Retained core removed) := {v | G.Adj core v.val}

def interior : Finset (Retained core removed) :=
  Finset.univ.filter (fun v => v ∉ rim G core removed)

structure Frame where
  core_kept : core ∉ removed
  independent : ∀ u ∈ removed, ∀ v ∈ removed, ¬ G.Adj u v
  deleted_dart : ∃ d : G.Dart, d.fst ∈ removed
  degree_bound : ∀ v : Retained core removed, (exterior G core removed).degree v ≤ 3
  bipartite : ((exterior G core removed).induce (rim G core removed)).IsBipartite
  boundaryVertex : Retained core removed
  closingVertex : Retained core removed
  seed : Retained core removed
  boundary_mem : boundaryVertex ∈ rim G core removed
  closing_interior : closingVertex ∈ interior G core removed
  seed_interior : seed ∈ interior G core removed
  seed_internal : ∀ v, (exterior G core removed).Adj seed v → v ∈ interior G core removed
  boundary_edge : (exterior G core removed).Adj closingVertex boundaryVertex
  seed_edge : (exterior G core removed).Adj closingVertex seed
  connected :
    ((exterior G core removed).induce {v | v ∈ interior G core removed ∧ v ≠ seed}).Connected

variable {G core removed} (P : Frame G core removed)

local notation "H" => exterior G core removed
local notation "B" => rim G core removed
local notation "I" => interior G core removed
local notation "K" => keptGraph G removed

include P

theorem exterior_colouring :
    ∃ C : (H).Coloring (Fin 3), ∀ v ∈ B, C v ≠ 2 := by
  obtain ⟨boundary⟩ := P.bipartite
  let read : {v : Retained core removed // v ∉ I} → B := fun v =>
    ⟨v.val,by simpa [interior] using v.property⟩
  let initial : ((H).induce {v | v ∉ I}).Coloring (Fin 3) :=
    .mk (fun v => (boundary (read v)).castSucc) (by
      intro a b edge eq
      exact boundary.valid (show ((H).induce B).Adj (read a) (read b) from edge)
        (Fin.ext (congrArg (fun x : Fin 3 => x.val) eq)))
  have out : P.boundaryVertex ∉ I := by
    simpa [interior] using P.boundary_mem
  obtain ⟨C,_,kept⟩ :=
    OrderedBoundaryColouring.coupled_extension_of_connected_deletion H I
      P.seed_interior out P.closing_interior P.seed_internal P.boundary_edge P.seed_edge
      P.degree_bound P.connected initial
  refine ⟨C,?_⟩
  intro v hv eq
  have vOut : v ∉ I := by simpa [interior] using hv
  have same := (kept v vOut).symm.trans eq
  change (boundary (read ⟨v,vOut⟩)).castSucc = 2 at same
  have count := (boundary (read ⟨v,vOut⟩)).isLt
  have conflict := congrArg Fin.val same
  change (boundary (read ⟨v,vOut⟩)).val = 2 at conflict
  omega

theorem retained_colouring : (K).Colorable 3 := by
  obtain ⟨C,avoids⟩ := exterior_colouring P
  let value (v : ↥((↑removed : Set V)ᶜ)) : Fin 3 :=
    if side : v.val ≠ core then C ⟨v.val,v.property,side⟩ else 2
  refine ⟨.mk value ?_⟩
  intro a b edge
  have old : G.Adj a.val b.val := edge
  by_cases ha : a.val ≠ core <;> by_cases hb : b.val ≠ core
  · simp only [value,dite_eq_left ha,dite_eq_left hb]
    exact C.valid (show (H).Adj ⟨a.val,a.property,ha⟩ ⟨b.val,b.property,hb⟩ from edge)
  · have eq := not_ne_iff.mp hb
    simp only [value,dite_eq_left ha,dite_eq_right hb]
    exact avoids ⟨a.val,a.property,ha⟩ (by simpa only [rim,Set.mem_ofPred_eq,← eq] using old.symm)
  · have eq := not_ne_iff.mp ha
    simp only [value,dite_eq_right ha,dite_eq_left hb]
    exact (avoids ⟨b.val,b.property,hb⟩ (by
      simpa only [rim,Set.mem_ofPred_eq,← eq] using old)).symm
  · exact (old.ne ((not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm)).elim

/-- All smaller darts are unchanged ambient darts. A dart at a removed
vertex witnesses strict descent. -/
theorem strict_darts : Nat.card (K).Dart < Nat.card G.Dart := by
  let lift (d : (K).Dart) : G.Dart := ⟨(d.fst.val,d.snd.val),d.adj⟩
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective lift
  · intro a b same
    exact SimpleGraph.Dart.ext a b
      (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) same))
        (Subtype.ext (congrArg (fun d : G.Dart => d.snd) same)))
  · intro all
    obtain ⟨d,lost⟩ := P.deleted_dart
    obtain ⟨e,eq⟩ := all d
    have same : e.fst.val = d.fst := congrArg (fun d : G.Dart => d.fst) eq
    exact e.fst.property (by rwa [same])

theorem colourable : G.Colorable 4 := by
  obtain ⟨C⟩ := retained_colouring P
  exact ⟨IndependentThreeColourExtension.reconstruct G ↑removed P.independent C⟩

end
end FourColor.SubcubicRimColouring
