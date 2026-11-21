import MettapediaFourColor.NativeOffCoreFourDegree
import MettapediaFourColor.NativeSevenOddColouring

/-!
# A four-star absorbs a secondary exceptional vertex

The selected opposite pair is folded into the marked core. One remaining
rim vertex may have degree up to eight: its two erased incidences restore
the noncore upper bound of six. Every remote output vertex keeps its old
degree. If the opposite vertex is odd, the exact odd budget drops by one.
The eight-odd input therefore has a complete colouring through the closed
seven-odd theorem, without a smaller-colouring assumption.

The occurrence hypotheses are geometric. This law does not assert that
every saturated source supplies such a four-star.
-/
namespace FourColor.NativeSecondaryCoreFold

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d) (side : Fin 4) (unmerged : side = 1 ∨ side = 3)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0
local notation "b" => neighbour R d side

include geometry four minimum legal unmerged

theorem upper
    (old : ∀ v, v ≠ c → v ≠ b → degree R v ≤ 6)
    (secondary : degree R b ≤ 8) :
    ∀ v, v ≠ q c → degree S v ≤ 6 := by
  intro v away
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v away
  have fixed := NativeOffCoreFourDegree.odd_label R d geometry four side unmerged
  by_cases hit : label R d b = v.val
  · have same : v.val = b := hit.symm.trans fixed
    have bound : degree R v.val ≤ 8 := same ▸ secondary
    rcases unmerged with rfl | rfl
    · rw [ite_eq_left hit] at balance
      omega
    · rw [ite_eq_left hit] at balance
      omega
  · have notSecondary : v.val ≠ b := by
      intro same
      exact hit (fixed.trans same.symm)
    have bound := old v.val
      (NativeCoreFourUpper.original_away R d legal v away) notSecondary
    omega

theorem strict_operation
    (old : ∀ v, v ≠ c → v ≠ b → degree R v ≤ 6)
    (secondary : degree R b ≤ 8)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v) :
    Geometry S ∧ Nat.card (S).D < Nat.card R.D ∧
      (∀ v, v ≠ q c → degree S v ≤ 6) ∧
      (∀ v, v ≠ q c → ¬ (rotationPrimalGraph S).Adj (q c) v → 5 ≤ degree S v) ∧
      (NativeCoreParity.oddOutside S (q c)).card +
        (if Odd (degree R (neighbour R d 2)) then 1 else 0) =
          (NativeCoreParity.oddOutside R c).card ∧
      (∀ C : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, v ≠ R.vertOf d → full v = C (q v)) := by
  have strict : Nat.card (S).D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using
      reduced_strict_darts R d geometry four minimum legal
  exact ⟨sphere_reduced R d geometry four minimum legal, strict,
    upper R d geometry four minimum legal side unmerged old secondary,
    NativeCoreFourFold.remote_minimum R d geometry four minimum legal remote,
    NativeCoreParity.four_budget_exact R d geometry four minimum legal,
    FourFoldFourColouring.reconstruct R d geometry four minimum legal⟩

theorem colourable
    (old : ∀ v, v ≠ c → v ≠ b → degree R v ≤ 6)
    (secondary : degree R b ≤ 8)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 8)
    (opposite : Odd (degree R (neighbour R d 2))) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨sphere, _, higher, lower, account, reconstruct⟩ :=
    strict_operation R d geometry four minimum legal side unmerged old secondary remote
  have paid : (NativeCoreParity.oddOutside S (q c)).card ≤ 7 := by
    rw [ite_eq_left opposite] at account
    omega
  have complete := NativeSevenOdd.colourable S (q c) sphere higher lower paid
  obtain ⟨full, _⟩ := reconstruct complete.some
  exact ⟨full⟩

omit legal side unmerged in
theorem legal_of_chord
    (chord : (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3)) :
    LegalPair R d := by
  rcases EulerianFourStarSupply.legal_pair R d geometry four minimum with first | second
  · exact ⟨first.1, first.2⟩
  · exact (second.2 chord).elim

omit legal in
theorem colourable_of_chord
    (old : ∀ v, v ≠ c → v ≠ b → degree R v ≤ 6)
    (secondary : degree R b ≤ 8)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 8)
    (opposite : Odd (degree R (neighbour R d 2)))
    (chord : (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3)) :
    (rotationPrimalGraph R).Colorable 4 :=
  colourable R d geometry four minimum
    (legal_of_chord R d geometry four minimum chord) side unmerged
    old secondary remote odd opposite

end
end FourColor.NativeSecondaryCoreFold
