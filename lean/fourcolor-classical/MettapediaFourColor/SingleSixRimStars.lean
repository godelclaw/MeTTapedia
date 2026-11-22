import MettapediaFourColor.SingleSixRimGeometry
import MettapediaFourColor.FiveRimAnnulus

/-!
# Actual outer stars at every wheel width with one six-valent neighbour

The final outgoing position defines each ordinary outer vertex. At the
exceptional rim vertex, one extra outer neighbour lies between the two
end positions. Complete cyclic stars supply all three facial passages;
their labels are not assumed distinct.
-/
namespace FourColor.SingleSixRimStars

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)
  (five : ∀ i : Fin (n + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) = 6)

abbrev A := PuncturedStarReturns.rim rotation d (n := n)
abbrev turn := FiveRimAnnulus.turn rotation d cyclic arity tri

def boundary (i : Fin (n + 5)) : V :=
  (turn rotation d cyclic arity tri i (if i = 0 then 5 else 4)).snd

def extra : V := (turn rotation d cyclic arity tri 0 4).snd

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

include five six in
theorem degree_at (i : Fin (n + 5)) :
    G.degree (A rotation d (n := n) i) = if i = 0 then 6 else 5 := by
  split_ifs with atZero
  · subst i
    exact six
  · exact five i atZero

include five six in
theorem lower (i : Fin (n + 5)) : 5 ≤ G.degree (A rotation d (n := n) i) := by
  rw [degree_at rotation d five six]
  split_ifs <;> omega

theorem boundary_zero : B 0 = (turn rotation d cyclic arity tri 0 5).snd := by
  simp [boundary]

theorem boundary_nonzero (i : Fin (n + 5)) (away : i ≠ 0) :
    B i = (turn rotation d cyclic arity tri i 4).snd := by simp [boundary,away]

include five six in
theorem last_value (i : Fin (n + 5)) :
    (turn rotation d cyclic arity tri i (G.degree (A rotation d (n := n) i) - 1)).snd = B i := by
  by_cases atZero : i = 0
  · subst i
    rw [six]
    exact (boundary_zero rotation d cyclic arity tri).symm
  · rw [five i atZero]
    exact (boundary_nonzero rotation d cyclic arity tri i atZero).symm

include five six in
theorem three (i : Fin (n + 5)) : (turn rotation d cyclic arity tri i 3).snd = B (i - 1) := by
  have seam := EvenWheelBoundaryReading.last_seam rotation d cyclic arity tri (i - 1)
  rw [sub_add_cancel] at seam
  exact seam.symm.trans (last_value rotation d cyclic arity tri five six (i - 1))

include five six in
theorem last_corner (i : Fin (n + 5)) : Corner rotation (A rotation d (n := n) i) (B i)
    (A rotation d (n := n) (i + 1)) := by
  have period := FacialStarCompletion.pow_degree rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i)
  change (rotation.vertexRotation ^ G.degree (A rotation d (n := n) i)) _ = _ at period
  have original := FiveRimAnnulus.corner rotation d cyclic arity tri i
    (G.degree (A rotation d (n := n) i) - 1)
  have positive := lower rotation d five six i
  have endpoint : (turn rotation d cyclic arity tri i
      (G.degree (A rotation d (n := n) i) - 1 + 1)).snd = A rotation d (n := n) (i + 1) := by
    change ((rotation.vertexRotation ^ (G.degree (A rotation d (n := n) i) - 1 + 1)) _).snd = _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ G.degree (A rotation d (n := n) i)),period]
    rfl
  change Corner rotation (A rotation d (n := n) i)
    (turn rotation d cyclic arity tri i (G.degree (A rotation d (n := n) i) - 1)).snd
    (turn rotation d cyclic arity tri i
      (G.degree (A rotation d (n := n) i) - 1 + 1)).snd at original
  rw [last_value rotation d cyclic arity tri five six,endpoint] at original
  exact original

include five six in
theorem inner_corner (i : Fin (n + 5)) (away : i ≠ 0) :
    Corner rotation (A rotation d (n := n) i) (B (i - 1)) (B i) := by
  have original := FiveRimAnnulus.corner rotation d cyclic arity tri i 3
  rw [three rotation d cyclic arity tri five six,
    ← boundary_nonzero rotation d cyclic arity tri i away] at original
  exact original

def previous (i : Fin (n + 5)) : V := if i = 0 then X else B (i - 1)
def next (i : Fin (n + 5)) : V := if i = -1 then X else B (i + 1)

theorem previous_zero : previous rotation d cyclic arity tri 0 = X := by simp [previous]
theorem next_last : next rotation d cyclic arity tri (-1) = X := by simp [next]

include five six in
theorem before (i : Fin (n + 5)) :
    Corner rotation (B i) (next rotation d cyclic arity tri i) (A rotation d (n := n) (i + 1)) := by
  by_cases atEnd : i = -1
  · subst i
    have original := FiveRimAnnulus.corner rotation d cyclic arity tri (0 : Fin (n + 5)) 3
    have supplied : Corner rotation (A rotation d (n := n) 0) (B (-1)) X := by
      have position : (turn rotation d cyclic arity tri 0 3).snd = B (-1) := by
        simpa only [zero_sub] using three rotation d cyclic arity tri five six 0
      change Corner rotation (A rotation d (n := n) 0) (turn rotation d cyclic arity tri 0 3).snd X
        at original
      rwa [position] at original
    have lastNext : (-1 : Fin (n + 5)) + 1 = 0 := by abel
    change Corner rotation (B (-1)) (next rotation d cyclic arity tri (-1))
      (A rotation d (n := n) ((-1 : Fin (n + 5)) + 1))
    rw [lastNext]
    rw [next_last]
    exact Corner.rotate rotation tri supplied
  · have away : i + 1 ≠ (0 : Fin (n + 5)) := by
      intro same
      apply atEnd
      calc
        i = i + 1 - 1 := by abel
        _ = -1 := by rw [same]; simp only [zero_sub]
    have original := Corner.rotate rotation tri
      (inner_corner rotation d cyclic arity tri five six (i + 1) away)
    simpa only [add_sub_cancel_right,next,ite_eq_right atEnd] using original

include five six in
theorem middle (i : Fin (n + 5)) :
    Corner rotation (B i) (A rotation d (n := n) (i + 1)) (A rotation d (n := n) i) :=
  Corner.rotate rotation tri (last_corner rotation d cyclic arity tri five six i)

include five six in
theorem after (i : Fin (n + 5)) :
    Corner rotation (B i) (A rotation d (n := n) i) (previous rotation d cyclic arity tri i) := by
  by_cases atStart : i = 0
  · subst i
    have original := FiveRimAnnulus.corner rotation d cyclic arity tri (0 : Fin (n + 5)) 4
    have supplied : Corner rotation (A rotation d (n := n) 0) X (B 0) := by
      rw [boundary_zero]
      exact original
    rw [previous_zero]
    exact Corner.rotate rotation tri (Corner.rotate rotation tri supplied)
  · simpa only [previous,ite_eq_right atStart] using Corner.rotate rotation tri
      (Corner.rotate rotation tri (inner_corner rotation d cyclic arity tri five six i atStart))

include five six in
theorem last_ne_turn (i : Fin (n + 5)) (k : ℕ) (small : k < 3) :
    B i ≠ (turn rotation d cyclic arity tri i k).snd := by
  intro same
  have high := lower rotation d five six i
  have injective := WheelNeighborhood.neighbor_injective rotation
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i) cyclic
    (show G.degree (EvenWheelBoundaryReading.base rotation d cyclic arity tri i).fst =
      G.degree (A rotation d (n := n) i) from rfl) (by omega)
  have equal := injective
    (a₁ := ⟨G.degree (A rotation d (n := n) i) - 1,by omega⟩) (a₂ := ⟨k,by omega⟩)
    ((last_value rotation d cyclic arity tri five six i).trans same)
  have value := congrArg Fin.val equal
  change G.degree (A rotation d (n := n) i) - 1 = k at value
  omega

include five six in
theorem boundary_ne_hub (i : Fin (n + 5)) : B i ≠ d.fst := by
  intro same
  apply last_ne_turn rotation d cyclic arity tri five six i 1 (by decide)
  exact same.trans (FiveRimAnnulus.one rotation d cyclic arity tri i).symm

variable [DecidableEq V]
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)

include five six sphere low in
theorem boundary_ne_rim (i j : Fin (n + 5)) : B i ≠ A rotation d (n := n) j := by
  intro same
  have edge : G.Adj (A rotation d (n := n) i) (A rotation d (n := n) j) := by
    rw [← same]
    exact (last_corner rotation d cyclic arity tri five six i).1
  have relation := (SingleSixRimGeometry.supplied rotation d cyclic arity tri sphere low
    five six.le i j).mp edge
  rcases cycleGraph_adj.mp relation with previous | next
  · have index : j = i - 1 := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp previous).symm
    apply last_ne_turn rotation d cyclic arity tri five six i 2 (by decide)
    exact same.trans (by rw [index,FiveRimAnnulus.two])
  · have index : j = i + 1 := by
      simpa only [add_comm] using sub_eq_iff_eq_add.mp next
    apply last_ne_turn rotation d cyclic arity tri five six i 0 (by decide)
    exact same.trans (by rw [index]; rfl)

omit [DecidableEq V] in
include six in
theorem tip_positions : Function.Injective
    (fun k : Fin 6 => (turn rotation d cyclic arity tri 0 k.val).snd) :=
  WheelNeighborhood.neighbor_injective rotation
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri (0 : Fin (n + 5)))
    cyclic six (by decide)

omit [DecidableEq V] in
include six in
theorem extra_ne_hub : X ≠ d.fst := by
  intro same
  have equal := tip_positions rotation d cyclic arity tri six (a₁ := 4) (a₂ := 1)
    (same.trans (FiveRimAnnulus.one rotation d cyclic arity tri 0).symm)
  exact (by decide : (4 : Fin 6) ≠ 1) equal

include five six sphere low in
theorem extra_ne_rim (j : Fin (n + 5)) : X ≠ A rotation d (n := n) j := by
  intro same
  have adjacent : G.Adj (A rotation d (n := n) 0) (A rotation d (n := n) j) := by
    rw [← same]
    have edge := (turn rotation d cyclic arity tri 0 4).adj
    rw [FiveRimAnnulus.source] at edge
    exact edge
  have relation := (SingleSixRimGeometry.supplied rotation d cyclic arity tri sphere low
    five six.le 0 j).mp adjacent
  rcases cycleGraph_adj.mp relation with previous | next
  · have index : j = (0 : Fin (n + 5)) - 1 := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp previous).symm
    have equal := tip_positions rotation d cyclic arity tri six (a₁ := 4) (a₂ := 2)
      (same.trans ((congrArg (A rotation d (n := n)) index).trans
        (FiveRimAnnulus.two rotation d cyclic arity tri 0).symm))
    exact (by decide : (4 : Fin 6) ≠ 2) equal
  · have index : j = (0 : Fin (n + 5)) + 1 := by
      simpa using sub_eq_iff_eq_add.mp next
    have equal := tip_positions rotation d cyclic arity tri six (a₁ := 4) (a₂ := 0)
      (same.trans (by rw [index]; rfl))
    exact (by decide : (4 : Fin 6) ≠ 0) equal

omit [DecidableEq V] in
include six in
theorem extra_ne_first : X ≠ B 0 := by
  intro same
  rw [boundary_zero] at same
  have equal := tip_positions rotation d cyclic arity tri six (a₁ := 4) (a₂ := 5) same
  exact (by decide : (4 : Fin 6) ≠ 5) equal

omit [DecidableEq V] in
include five six in
theorem extra_ne_last : X ≠ B (-1) := by
  intro same
  have equal := tip_positions rotation d cyclic arity tri six (a₁ := 4) (a₂ := 3)
    (same.trans (by simpa using
      (three rotation d cyclic arity tri five six 0).symm))
  exact (by decide : (4 : Fin 6) ≠ 3) equal

omit [DecidableEq V] in
include five six in
theorem neighbours_five (i : Fin (n + 5)) (away : i ≠ 0) (v : V)
    (adjacent : G.Adj (A rotation d (n := n) i) v) :
    v = A rotation d (n := n) (i + 1) ∨ v = d.fst ∨ v = A rotation d (n := n) (i - 1) ∨
      v = B (i - 1) ∨ v = B i := by
  obtain ⟨k,bound,equal⟩ := FacialStarCompletion.covers rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i)
    (⟨(A rotation d (n := n) i,v),adjacent⟩ : G.Dart) rfl
  have value : (turn rotation d cyclic arity tri i k).snd = v :=
    congrArg (fun a : G.Dart => a.snd) equal
  change k < G.degree (A rotation d (n := n) i) at bound
  rw [five i away] at bound
  interval_cases k
  · exact Or.inl (value.symm.trans (FiveRimAnnulus.zero rotation d cyclic arity tri i))
  · exact Or.inr (Or.inl (value.symm.trans (FiveRimAnnulus.one rotation d cyclic arity tri i)))
  · exact Or.inr (Or.inr (Or.inl
      (value.symm.trans (FiveRimAnnulus.two rotation d cyclic arity tri i))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (value.symm.trans (three rotation d cyclic arity tri five six i)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (value.symm.trans (boundary_nonzero rotation d cyclic arity tri i away).symm))))

omit [DecidableEq V] in
include five six in
theorem neighbours_six (v : V) (adjacent : G.Adj (A rotation d (n := n) 0) v) :
    v = A rotation d (n := n) 1 ∨ v = d.fst ∨ v = A rotation d (n := n) (-1) ∨
      v = B (-1) ∨ v = X ∨ v = B 0 := by
  obtain ⟨k,bound,equal⟩ := FacialStarCompletion.covers rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri (0 : Fin (n + 5)))
    (⟨(A rotation d (n := n) 0,v),adjacent⟩ : G.Dart) rfl
  have value : (turn rotation d cyclic arity tri 0 k).snd = v :=
    congrArg (fun a : G.Dart => a.snd) equal
  change k < G.degree (A rotation d (n := n) 0) at bound
  rw [six] at bound
  interval_cases k
  · exact Or.inl (value.symm.trans (FiveRimAnnulus.zero rotation d cyclic arity tri 0))
  · exact Or.inr (Or.inl (value.symm.trans (FiveRimAnnulus.one rotation d cyclic arity tri 0)))
  · exact Or.inr (Or.inr (Or.inl
      (value.symm.trans (FiveRimAnnulus.two rotation d cyclic arity tri 0))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (value.symm.trans (three rotation d cyclic arity tri five six 0)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl value.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (value.symm.trans (boundary_zero rotation d cyclic arity tri).symm)))))

end
end FourColor.SingleSixRimStars
