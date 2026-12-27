import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftLower

/-!
# An optimal seven-bit vertex protocol for every odd charge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

/-- Four cut selectors, the odd side, its last selector and the endpoint. -/
def protocol (h : U) : Search :=
  alice (fun x => (ClauseLift.cut x).1.1) fun a =>
  alice (fun x => (ClauseLift.cut x).1.2) fun b =>
  alice (fun x => (ClauseLift.cut x).2.1) fun c =>
  alice (fun x => (ClauseLift.cut x).2.2) fun d =>
  bob (fun y => side h (read (fill ((a,b),(c,d)) false false) y)) fun s =>
  alice (inner s) fun j =>
  bob (fun y => bad h (first s true) (read (fill ((a,b),(c,d)) s j) y)) fun t =>
  .leaf (first s t)

theorem depth (h : U) : (protocol h).depth = 7 :=
  adepth _ _ fun _ => adepth _ _ fun _ => adepth _ _ fun _ => adepth _ _ fun _ =>
    bdepth _ _ fun _ => adepth _ _ fun _ => bdepth _ _ fun _ => rfl

theorem correct (h : U) : solves h (protocol h) := by
  intro x y
  unfold protocol
  rw [aout,aout,aout,aout,bout,aout,bout,Tree.output]
  have e (s) : bad h (first s true) (read (fill (ClauseLift.cut x) s (inner s x)) y) =
      bad h (first s true) (read x y) := by
    unfold bad
    rw [selected]
  let k := side h (read (fill (ClauseLift.cut x) false false) y)
  change wins h (first k (bad h (first k true) (read (fill (ClauseLift.cut x) k (inner k x)) y))) x y
  rw [e,show k = _ from signal h x y]
  exact endpoint h _

theorem minimum (h : U) : IsLeast {d | ∃ t : Search, solves h t ∧ t.depth = d} 7 := by
  refine ⟨⟨protocol h,correct h,depth h⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (lower h t ht).2

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
