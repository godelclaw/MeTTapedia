import MettapediaFourColor.SingleSixOuterExtra

/-!
# The complete outer circuit and its actual rim incidences

The extra tip neighbour and all ordinary outer positions form one
injective cycle at every hub width at least five. Their complete adjacency to the removed rim is
supplied by the original cyclic stars: ordinary positions meet two
consecutive rim vertices; the extra position meets only the tip.
-/
namespace FourColor.SingleSixOuterCircuit

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing
open SingleSixRimStars (A boundary extra)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ} (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = n + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (n + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

def circuit : Fin (n + 6) → V := Fin.cases X B

include five six sphere low degrees in
theorem injective : Function.Injective (circuit rotation d cyclic arity tri) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · intro _
      rfl
    · intro same
      exact (SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low
        degrees j same).elim
  · refine Fin.cases ?_ (fun j => ?_) b
    · intro same
      exact (SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low
        degrees i same.symm).elim
    · intro same
      exact congrArg Fin.succ (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri
        five six sphere low degrees same)

omit [DecidableEq V] in
include five six in
theorem initial : G.Adj X (B 0) := by
  have edge := (SingleSixRimStars.after rotation d cyclic arity tri five six 0).2.1
  rw [SingleSixRimStars.previous_zero] at edge
  exact edge.symm

omit [DecidableEq V] in
include five six in
theorem final : G.Adj (B (-1)) X := by
  have edge := (SingleSixRimStars.before rotation d cyclic arity tri five six (-1)).1
  rwa [SingleSixRimStars.next_last] at edge

omit [DecidableEq V] in
include five six in
theorem ordinary_edge (i : Fin (n + 5)) (away : i ≠ -1) : G.Adj (B i) (B (i + 1)) := by
  have edge := (SingleSixRimStars.before rotation d cyclic arity tri five six i).1
  simpa only [SingleSixRimStars.next,ite_eq_right away] using edge

omit [DecidableEq V] in
include five six in
theorem edges (a : Fin (n + 6)) : G.Adj (circuit rotation d cyclic arity tri a)
    (circuit rotation d cyclic arity tri (a + 1)) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact initial rotation d cyclic arity tri five six
  · by_cases atEnd : i = -1
    · subst i
      have index : ((-1 : Fin (n + 5)).succ + 1 : Fin (n + 6)) = 0 := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_succ,Fin.coe_neg_one,Fin.val_one,Fin.val_zero]
        change (n + 4 + 1 + 1) % (n + 6) = 0
        rw [show n + 4 + 1 + 1 = n + 6 by omega,Nat.mod_self]
      simpa only [index,circuit,Fin.cases_succ,Fin.cases_zero] using
        final rotation d cyclic arity tri five six
    · have notLast : i.val ≠ n + 4 := by
        intro same
        exact atEnd (Fin.ext (by simpa only [Fin.coe_neg_one] using same))
      have index : i.succ + 1 = (i + 1).succ := by
        apply Fin.ext
        have bound := i.isLt
        have first : i.val + 1 < n + 5 := by omega
        have second : i.val + 1 + 1 < n + 6 := by omega
        simp only [Fin.val_add,Fin.val_succ,Fin.val_one,
          Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt second]
      rw [index]
      exact ordinary_edge rotation d cyclic arity tri five six i atEnd

omit [DecidableEq V] in
include five six in
theorem away_hub (i : Fin (n + 6)) : circuit rotation d cyclic arity tri i ≠ d.fst := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six
  · exact SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six j

include five six sphere low in
theorem away_rim (i : Fin (n + 6)) (j : Fin (n + 5)) :
    circuit rotation d cyclic arity tri i ≠ A rotation d (n := n) j := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six sphere low j
  · exact SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six sphere low k j

include five six sphere low degrees in
theorem ordinary_incidence (i j : Fin (n + 5)) :
    G.Adj (B i) (A rotation d (n := n) j) ↔ j = i ∨ j = i + 1 := by
  constructor
  · intro edge
    by_cases atTip : j = 0
    · subst j
      rcases SingleSixRimStars.neighbours_six rotation d cyclic arity tri five six (B i)
          edge.symm with next | hub | previous | last | middle | first
      · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
          sphere low i 1 next).elim
      · exact (SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six i hub).elim
      · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
          sphere low i (-1) previous).elim
      · have index := SingleSixOuterRow.boundary_injective rotation d cyclic arity tri five six
          sphere low degrees last
        right
        rw [index]
        abel
      · exact (SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low
          degrees i middle.symm).elim
      · exact Or.inl (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri five six
          sphere low degrees first).symm
    · rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six j atTip
          (B i) edge.symm with next | hub | previous | left | right
      · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
          sphere low i (j + 1) next).elim
      · exact (SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six i hub).elim
      · exact (SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri five six
          sphere low i (j - 1) previous).elim
      · have index := SingleSixOuterRow.boundary_injective rotation d cyclic arity tri five six
          sphere low degrees left
        exact Or.inr (sub_eq_iff_eq_add.mp index.symm)
      · exact Or.inl (SingleSixOuterRow.boundary_injective rotation d cyclic arity tri five six
          sphere low degrees right).symm
  · rintro (equal | equal)
    · subst j
      exact (SingleSixRimStars.middle rotation d cyclic arity tri five six i).2.1
    · subst j
      exact (SingleSixRimStars.middle rotation d cyclic arity tri five six i).1

include five six sphere low degrees in
theorem extra_incidence (j : Fin (n + 5)) : G.Adj X (A rotation d (n := n) j) ↔ j = 0 := by
  constructor
  · intro edge
    by_contra away
    rcases SingleSixRimStars.neighbours_five rotation d cyclic arity tri five six j away
        X edge.symm with next | hub | previous | left | right
    · exact SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six sphere low _ next
    · exact SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six hub
    · exact SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri five six
        sphere low _ previous
    · exact SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low degrees
        (j - 1) left
    · exact SingleSixOuterExtra.distinct rotation d cyclic arity tri five six sphere low
        degrees j right
  · rintro rfl
    have edge := (SingleSixRimStars.turn rotation d cyclic arity tri 0 4).adj
    rw [FiveRimAnnulus.source] at edge
    exact edge.symm

end
end FourColor.SingleSixOuterCircuit
