import MettapediaFourColor.MixedCapRepair
import MettapediaFourColor.CappedAnnulusSphere
import MettapediaFourColor.ThetaCappedBandBase

/-!
# A closed constructive induction for freely mixed cap implementations

Each end independently chooses the collapsed, even-wheel, coupled or
exchanged shape. A literal quotient reaches the same terminal annulus.
The three repair implementations reconstruct from every complete terminal
field; all annular observations retain that field. The terminal colouring
is the existing uniform analytic band construction, without a size census.
-/

namespace FourColor.MixedCapFamily

open SimpleGraph CappedAnnulus
open Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Vertex (left right : Kind) (n : ℕ) := CappedAnnulus.Vertex (cap left) (cap right) n
abbrev graph (left right : Kind) (n : ℕ) := CappedAnnulus.graph (cap left) (cap right) n
abbrev rotation (left right : Kind) (n : ℕ) := CappedAnnulus.rotation (cap left) (cap right) n

def terminalIso (n : ℕ) : graph .collapsed .collapsed n ≃g ThetaCappedBand.graph false false n where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro ((u | u) | row) ((v | v) | other) <;> rfl

def baseColouring (n : ℕ) : (graph .collapsed .collapsed n).Coloring Color :=
  (ThetaCappedBand.baseColouring n).comp (terminalIso n).toHom

theorem two_repairs (left right : Kind) (n : ℕ)
    (field : (graph .collapsed .collapsed n).Coloring Color) :
    ∃ middle : (graph .collapsed right n).Coloring Color,
    ∃ full : (graph left right n).Coloring Color,
      (∀ v, v ∉ CappedAnnulus.rightActive (active right) (cap .collapsed) n →
        middle v = field (CappedAnnulus.rightProject (projection right) (cap .collapsed) n v)) ∧
      (∀ v, v ∉ CappedAnnulus.leftActive (active left) (cap right) n →
        full v = middle (CappedAnnulus.leftProject (projection left) (cap right) n v)) ∧
      ∀ row : Row n × Column, full (.inr row) = field (.inr row) :=
  CappedAnnulus.reconstruct_joint (projection left) (projection right) (active left) (active right)
    (unattached left false) (unattached right true) (repairs left) (repairs right) n field

theorem closed_induction (left right : Kind) (n : ℕ) :
    SphericalSixStarSupply.Sphere (graph left right n) (rotation left right n) ∧
      Nonempty ((graph left right n).Coloring Color) := by
  obtain ⟨_middle,full,_second,_first,_rows⟩ := two_repairs left right n (baseColouring n)
  exact ⟨CappedAnnulus.sphere (cap left) (cap right) n,⟨full⟩⟩

theorem whole_field (left right : Kind) (n : ℕ) :
    ∃ full : (graph left right n).Coloring Color,
      ∀ row : Row n × Column, full (.inr row) = baseColouring n (.inr row) := by
  obtain ⟨_middle,full,_second,_first,rows⟩ := two_repairs left right n (baseColouring n)
  exact ⟨full,rows⟩

def dartLoss (k : Kind) : ℕ := 6 * ((cap k).size - 9)

theorem cap_size_balance : ∀ k : Kind, (cap k).size = 9 + ((cap k).size - 9) := by
  intro k
  cases k <;> decide +kernel

theorem left_dart_decrease (left right : Kind) (n : ℕ) :
    Nat.card (graph left right n).Dart =
      Nat.card (graph .collapsed right n).Dart + dartLoss left := by
  have before := CappedAnnulus.dart_balance (cap left) (cap right) n
  have after := CappedAnnulus.dart_balance (cap .collapsed) (cap right) n
  rw [CappedAnnulus.vertex_count] at before after
  have size := cap_size_balance left
  change Nat.card (graph left right n).Dart + 12 =
    6 * ((cap left).size + (cap right).size + 16 * (n + 1)) at before
  change Nat.card (graph .collapsed right n).Dart + 12 =
    6 * (9 + (cap right).size + 16 * (n + 1)) at after
  dsimp only [dartLoss]
  omega

theorem right_dart_decrease (left right : Kind) (n : ℕ) :
    Nat.card (graph left right n).Dart =
      Nat.card (graph left .collapsed n).Dart + dartLoss right := by
  have before := CappedAnnulus.dart_balance (cap left) (cap right) n
  have after := CappedAnnulus.dart_balance (cap left) (cap .collapsed) n
  rw [CappedAnnulus.vertex_count] at before after
  have size := cap_size_balance right
  change Nat.card (graph left right n).Dart + 12 =
    6 * ((cap left).size + (cap right).size + 16 * (n + 1)) at before
  change Nat.card (graph left .collapsed n).Dart + 12 =
    6 * ((cap left).size + 9 + 16 * (n + 1)) at after
  dsimp only [dartLoss]
  omega

def pieces (left right : Kind) : ℕ :=
  (if left = .collapsed then 0 else 1) + (if right = .collapsed then 0 else 1)

theorem left_progress : ∀ left right : Kind, left ≠ .collapsed →
    pieces .collapsed right < pieces left right := by decide +kernel
theorem right_progress : ∀ left right : Kind, right ≠ .collapsed →
    pieces left .collapsed < pieces left right := by decide +kernel

theorem loss_values : dartLoss .wheel = 96 ∧ dartLoss .coupled = 114 ∧
    dartLoss .exchanged = 114 := by decide +kernel

theorem unbounded (left right : Kind) (bound : ℕ) :
    ∃ n, bound < Fintype.card (Vertex left right n) :=
  CappedAnnulus.unbounded (cap left) (cap right) bound

end
end FourColor.MixedCapFamily
