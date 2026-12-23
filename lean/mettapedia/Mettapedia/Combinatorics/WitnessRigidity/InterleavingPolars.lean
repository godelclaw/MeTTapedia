import Mettapedia.Combinatorics.WitnessRigidity.InterleavingBasis

/-!
# Reading strategies back from the two sides of a concept
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {g : Tree X} {h : Tree Y} {k : Tree Z}
variable {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → Z → Prop}
variable {I J : Type*} {F : I → Tree X} {G : J → Tree Y}
open Concept
theorem left_read (hg : Based F g) (z : Model R F G)
    (hz : g.cost (askPrice R F G) ≤ z)
    (he : ∀ i ∈ z.extent, Joint R (F i) h) : Joint R g h := by
  induction g generalizing z h with
  | done x =>
    obtain ⟨i,hi⟩ := hg
    rw [← hi]
    exact he i (ofObjects_le_iff.mp hz hi)
  | choose a f ih =>
    obtain ⟨⟨i,hi⟩,hb⟩ := hg
    rw [← hi]
    apply he
    apply extent_subset_extent_iff.mpr hz
    rw [Tree.cost_choose,extent_iInf]
    apply mem_iInter.mpr
    intro t
    apply (in_extent _ i).mpr
    intro j hj
    rw [hi]
    exact .left t (ih t (hb t) _ le_rfl (fun _ hx => rel_extent_intent (r := table R F G) hx hj))
  | reveal a f ih =>
    rw [Tree.cost_reveal] at hz
    exact .seeLeft (fun t => ih t (hg t) _ ((iSup_le_iff.mp hz) t) he)

theorem right_read (hh : Based G h) (z : Model R F G)
    (hz : z ≤ h.value (bidPrice R F G))
    (he : ∀ j ∈ z.intent, Joint R g (G j)) : Joint R g h := by
  induction h generalizing z g with
  | done y =>
    obtain ⟨j,hj⟩ := hh
    rw [← hj]
    exact he j (le_ofAttributes_iff.mp hz hj)
  | choose a f ih =>
    obtain ⟨⟨j,hj⟩,hb⟩ := hh
    rw [← hj]
    apply he
    apply intent_subset_intent_iff.mpr hz
    rw [Tree.value,intent_iSup]
    apply mem_iInter.mpr
    intro t
    apply (in_intent _ j).mpr
    intro i hi
    rw [hj]
    exact .right t (ih t (hb t) _ le_rfl (fun _ hx => rel_extent_intent (r := table R F G) hi hx))
  | reveal a f ih =>
    rw [Tree.value] at hz
    exact .seeRight (fun t => ih t (hh t) _ ((le_iInf_iff.mp hz) t) he)

theorem exact_model (hg : Based F g) (hh : Based G h) :
    Joint R g h ↔ g.cost (askPrice R F G) ≤ h.value (bidPrice R F G) := by
  refine ⟨fun p => p.price (price_rule R F G),fun hz => ?_⟩
  apply left_read hg _ hz
  intro i hi
  exact right_read hh (h.value (bidPrice R F G)) le_rfl (fun _ hj => rel_extent_intent (r := table R F G) hi hj)

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
