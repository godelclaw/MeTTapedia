import MettapediaFourColor.FiveRimAnnulus

/-!
# Complete outer stars of a chordless mixed wheel

The last outgoing position at each rim vertex defines the ordinary outer
boundary value. Actual facial seams identify it with position three at
the next vertex. A five-valent star has two outer neighbours; a six-valent
star has one additional neighbour between them. These statements retain
the complete actual stars without assuming distinct outer labels or a
simple outer circuit.
-/
namespace FourColor.MixedRimStars

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

abbrev R := PuncturedStarReturns.rim rotation d (n := n)
abbrev turn := FiveRimAnnulus.turn rotation d cyclic arity tri

def boundary (i : Fin (n + 5)) : V :=
  (turn rotation d cyclic arity tri i (G.degree (R rotation d (n := n) i) - 1)).snd

def extra (i : Fin (n + 5)) : V := (turn rotation d cyclic arity tri i 4).snd

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

theorem three (i : Fin (n + 5)) : (turn rotation d cyclic arity tri i 3).snd = B (i - 1) := by
  have seam := EvenWheelBoundaryReading.last_seam rotation d cyclic arity tri (i - 1)
  rw [sub_add_cancel] at seam
  exact seam.symm

theorem five_value (i : Fin (n + 5))
    (five : G.degree (R rotation d (n := n) i) = 5) :
    B i = (turn rotation d cyclic arity tri i 4).snd := by rw [boundary,five]

theorem six_value (i : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6) :
    B i = (turn rotation d cyclic arity tri i 5).snd := by rw [boundary,six]

variable (lower : ∀ i : Fin (n + 5), 5 ≤ G.degree (PuncturedStarReturns.rim rotation d i))

include lower in
theorem last_corner (i : Fin (n + 5)) : Corner rotation (R rotation d (n := n) i) (B i)
    (R rotation d (n := n) (i + 1)) := by
  have period := FacialStarCompletion.pow_degree rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i)
  change (rotation.vertexRotation ^ G.degree (R rotation d (n := n) i)) _ = _ at period
  have original := FiveRimAnnulus.corner rotation d cyclic arity tri i
    (G.degree (R rotation d (n := n) i) - 1)
  have positive : 5 ≤ G.degree (R rotation d (n := n) i) := lower i
  have endpoint : (turn rotation d cyclic arity tri i
      (G.degree (R rotation d (n := n) i) - 1 + 1)).snd =
      R rotation d (n := n) (i + 1) := by
    change ((rotation.vertexRotation ^ (G.degree (R rotation d (n := n) i) - 1 + 1)) _).snd = _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ G.degree (R rotation d (n := n) i)),period]
    rfl
  change Corner rotation (R rotation d (n := n) i) (B i) _ at original
  rwa [endpoint] at original

theorem five_corner (i : Fin (n + 5))
    (five : G.degree (R rotation d (n := n) i) = 5) :
    Corner rotation (R rotation d (n := n) i) (B (i - 1)) (B i) := by
  have original := FiveRimAnnulus.corner rotation d cyclic arity tri i 3
  rw [three rotation d cyclic arity tri,← five_value rotation d cyclic arity tri i five]
    at original
  exact original

theorem six_left (i : Fin (n + 5)) :
    Corner rotation (R rotation d (n := n) i) (B (i - 1)) (X i) := by
  have original := FiveRimAnnulus.corner rotation d cyclic arity tri i 3
  rw [three rotation d cyclic arity tri] at original
  exact original

theorem six_right (i : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6) :
    Corner rotation (R rotation d (n := n) i) (X i) (B i) := by
  rw [six_value rotation d cyclic arity tri i six]
  exact FiveRimAnnulus.corner rotation d cyclic arity tri i 4

include lower in
theorem last_ne_turn (i : Fin (n + 5)) (k : ℕ) (small : k < 3) :
    B i ≠ (turn rotation d cyclic arity tri i k).snd := by
  intro same
  have high : 5 ≤ G.degree (R rotation d (n := n) i) := lower i
  have injective := WheelNeighborhood.neighbor_injective rotation
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i) cyclic
    (show G.degree (EvenWheelBoundaryReading.base rotation d cyclic arity tri i).fst =
      G.degree (R rotation d (n := n) i) from rfl) (by omega)
  have equal := injective
    (a₁ := ⟨G.degree (R rotation d (n := n) i) - 1,by omega⟩) (a₂ := ⟨k,by omega⟩) same
  have values := congrArg Fin.val equal
  change G.degree (R rotation d (n := n) i) - 1 = k at values
  omega

include lower in
theorem boundary_ne_hub (i : Fin (n + 5)) : B i ≠ d.fst := by
  intro same
  exact last_ne_turn rotation d cyclic arity tri lower i 1 (by decide)
    (same.trans (FiveRimAnnulus.one rotation d cyclic arity tri i).symm)

variable (chordless : ∀ i j : Fin (n + 5),
  G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
    j = i - 1 ∨ j = i + 1)

include lower chordless in
theorem boundary_ne_rim (i j : Fin (n + 5)) : B i ≠ R rotation d (n := n) j := by
  intro same
  have edge : G.Adj (R rotation d (n := n) i) (R rotation d (n := n) j) := by
    rw [← same]
    exact (last_corner rotation d cyclic arity tri lower i).1
  rcases chordless i j edge with previous | next
  · exact last_ne_turn rotation d cyclic arity tri lower i 2 (by decide)
      (same.trans (by rw [previous,FiveRimAnnulus.two]))
  · exact last_ne_turn rotation d cyclic arity tri lower i 0 (by decide)
      (same.trans (by rw [next]; rfl))

theorem extra_ne_turn (i : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6)
    (k : ℕ) (small : k < 3) : X i ≠ (turn rotation d cyclic arity tri i k).snd := by
  intro same
  have injective := WheelNeighborhood.neighbor_injective rotation
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i) cyclic
    (show G.degree (EvenWheelBoundaryReading.base rotation d cyclic arity tri i).fst = 6
      from six) (by decide)
  have equal := injective (a₁ := ⟨4,by decide⟩) (a₂ := ⟨k,by omega⟩) same
  have values := congrArg Fin.val equal
  change 4 = k at values
  omega

theorem extra_ne_hub (i : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6) : X i ≠ d.fst := by
  intro same
  exact extra_ne_turn rotation d cyclic arity tri i six 1 (by decide)
    (same.trans (FiveRimAnnulus.one rotation d cyclic arity tri i).symm)

include chordless in
theorem extra_ne_rim (i j : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6) :
    X i ≠ R rotation d (n := n) j := by
  intro same
  have edge : G.Adj (R rotation d (n := n) i) (R rotation d (n := n) j) := by
    rw [← same]
    exact (six_left rotation d cyclic arity tri i).2.1
  rcases chordless i j edge with previous | next
  · exact extra_ne_turn rotation d cyclic arity tri i six 2 (by decide)
      (same.trans (by rw [previous,FiveRimAnnulus.two]))
  · exact extra_ne_turn rotation d cyclic arity tri i six 0 (by decide)
      (same.trans (by rw [next]; rfl))

theorem five_neighbours (i : Fin (n + 5))
    (five : G.degree (R rotation d (n := n) i) = 5) (v : V)
    (edge : G.Adj (R rotation d (n := n) i) v) :
    v = R rotation d (n := n) (i + 1) ∨ v = d.fst ∨
      v = R rotation d (n := n) (i - 1) ∨ v = B (i - 1) ∨ v = B i := by
  obtain ⟨k,bound,equal⟩ := FacialStarCompletion.covers rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i)
    (⟨(R rotation d (n := n) i,v),edge⟩ : G.Dart) rfl
  have value := congrArg (fun a : G.Dart => a.snd) equal
  change k < G.degree (R rotation d (n := n) i) at bound
  rw [five] at bound
  interval_cases k
  · exact Or.inl (value.symm.trans (FiveRimAnnulus.zero rotation d cyclic arity tri i))
  · exact Or.inr (Or.inl (value.symm.trans (FiveRimAnnulus.one rotation d cyclic arity tri i)))
  · exact Or.inr (Or.inr (Or.inl
      (value.symm.trans (FiveRimAnnulus.two rotation d cyclic arity tri i))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (value.symm.trans (three rotation d cyclic arity tri i)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (value.symm.trans (five_value rotation d cyclic arity tri i five).symm))))

theorem six_neighbours (i : Fin (n + 5))
    (six : G.degree (R rotation d (n := n) i) = 6) (v : V)
    (edge : G.Adj (R rotation d (n := n) i) v) :
    v = R rotation d (n := n) (i + 1) ∨ v = d.fst ∨
      v = R rotation d (n := n) (i - 1) ∨ v = B (i - 1) ∨ v = X i ∨ v = B i := by
  obtain ⟨k,bound,equal⟩ := FacialStarCompletion.covers rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic arity tri i)
    (⟨(R rotation d (n := n) i,v),edge⟩ : G.Dart) rfl
  have value := congrArg (fun a : G.Dart => a.snd) equal
  change k < G.degree (R rotation d (n := n) i) at bound
  rw [six] at bound
  interval_cases k
  · exact Or.inl (value.symm.trans (FiveRimAnnulus.zero rotation d cyclic arity tri i))
  · exact Or.inr (Or.inl (value.symm.trans (FiveRimAnnulus.one rotation d cyclic arity tri i)))
  · exact Or.inr (Or.inr (Or.inl
      (value.symm.trans (FiveRimAnnulus.two rotation d cyclic arity tri i))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (value.symm.trans (three rotation d cyclic arity tri i)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl value.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (value.symm.trans (six_value rotation d cyclic arity tri i six).symm)))))

end
end FourColor.MixedRimStars
