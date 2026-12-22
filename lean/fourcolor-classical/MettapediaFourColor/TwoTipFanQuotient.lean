import MettapediaFourColor.TwoTipPairedFanRepair
import MettapediaFourColor.SingleClusterCarrier

/-!
# The joint two-tip repair consumes a literal cluster quotient

Both petal paths and their shared hub lie in one cluster with their rigid
hats. Every other vertex and edge is retained. A complete quotient
colouring supplies one whole exterior field; a single preparation repairs
both paths simultaneously. Connectedness and planar admission remain
geometric obligations on the actual occurrence.
-/
namespace FourColor.TwoTipFanQuotient

open SimpleGraph Color PairedFanReconstruction
open TwoTipPairedFan TwoTipPairedFanRepair
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} {m n : ℕ} {H : SimpleGraph V} (a b : V)
  (hatA : Fin (m + 1) → V) (freeA : Fin m → V)
  (hatB : Fin (n + 1) → V) (freeB : Fin n → V)

def cluster : Set (TwoTipPairedFan.Vertex V m n) :=
  {x | match x with
    | .inl v => v ∈ rigid hatA hatB
    | .inr _ => True}

abbrev quotient := SingleClusterQuotient.quotient (cluster hatA hatB)
abbrev source := SingleClusterQuotient.source (cluster hatA hatB)
  (graph H a b hatA freeA hatB freeB)

variable (independent : ∀ v ∈ rigid hatA hatB, ∀ w ∈ rigid hatA hatB, ¬ H.Adj v w)

def exteriorColor (C : (source (H := H) a b hatA freeA hatB freeB).Coloring Color) :
    H.Coloring Color :=
  .mk (fun v => C (quotient hatA hatB (.inl v))) (by
    intro v w edge same
    by_cases equal : quotient hatA hatB (.inl v) = quotient hatA hatB (.inl w)
    · rcases (SingleClusterQuotient.quotient_eq (cluster hatA hatB)).mp equal with eq | both
      · exact edge.ne (Sum.inl.inj eq)
      · exact independent v both.1 w both.2 edge
    · exact C.valid (SimpleGraph.map_adj_apply'
        (show (graph H a b hatA freeA hatB freeB).Adj (.inl v) (.inl w) from edge)
        equal) same)

theorem source_rigid (C : (source (H := H) a b hatA freeA hatB freeB).Coloring Color)
    (v : V) (inside : v ∈ rigid hatA hatB) :
    exteriorColor a b hatA freeA hatB freeB independent C v = C none := by
  change C (quotient hatA hatB (.inl v)) = C none
  exact congrArg C (SingleClusterQuotient.quotient_inside (cluster hatA hatB) inside)

theorem source_tip (C : (source (H := H) a b hatA freeA hatB freeB).Coloring Color)
    (v : V) (endpoint : v = a ∨ v = b) (outside : v ∉ rigid hatA hatB) :
    exteriorColor a b hatA freeA hatB freeB independent C v ≠ C none := by
  have core : quotient hatA hatB (.inr none) = none :=
    SingleClusterQuotient.quotient_inside (cluster hatA hatB) True.intro
  have different : quotient hatA hatB (.inl v) ≠ quotient hatA hatB (.inr none) := by
    rw [core]
    exact fun same => outside ((SingleClusterQuotient.quotient_none (cluster hatA hatB) _).mp same)
  have edge : (graph H a b hatA freeA hatB freeB).Adj (.inl v) (.inr none) := endpoint
  have proper := C.valid (SimpleGraph.map_adj_apply' edge different)
  change C (quotient hatA hatB (.inl v)) ≠ C none
  simpa only [core] using proper

include independent in
theorem reconstruct (different : a ≠ b) (first_outside : a ∉ rigid hatA hatB)
    (second_outside : b ∉ rigid hatA hatB) (extra : V)
    (geometry : H.Adj a b ∨ ∀ w, H.Adj a w → w ∈ rigid hatA hatB ∨ w = extra)
    (C : (source (H := H) a b hatA freeA hatB freeB).Coloring Color) :
    ∃ D : H.Coloring Color,
    ∃ h : History (exteriorColor a b hatA freeA hatB freeB independent C) D,
      h.length ≤ 1 ∧ ∃ F : (graph H a b hatA freeA hatB freeB).Coloring Color,
        (∀ v, F (.inl v) = D v) ∧ F (.inr none) = C none ∧
          ∀ v, v ≠ a → D v = exteriorColor a b hatA freeA hatB freeB independent C v := by
  apply TwoTipPairedFanRepair.repair a b extra hatA freeA hatB freeB different geometry
    (exteriorColor a b hatA freeA hatB freeB independent C) (C none)
  · exact source_tip a b hatA freeA hatB freeB independent C a (Or.inl rfl) first_outside
  · exact source_tip a b hatA freeA hatB freeB independent C b (Or.inr rfl) second_outside
  · intro i
    exact source_rigid a b hatA freeA hatB freeB independent C _ (Or.inl ⟨i,rfl⟩)
  · intro j
    exact source_rigid a b hatA freeA hatB freeB independent C _ (Or.inr ⟨j,rfl⟩)

theorem cluster_connected
    (attached : ∀ v ∈ rigid hatA hatB, ∃ p : Petal m ⊕ Petal n,
      (graph H a b hatA freeA hatB freeB).Adj (.inl v) (.inr (some p))) :
    ((graph H a b hatA freeA hatB freeB).induce (cluster hatA hatB)).Connected := by
  let hub : cluster hatA hatB := ⟨.inr none,True.intro⟩
  have petal (p : Petal m ⊕ Petal n) :
      ((graph H a b hatA freeA hatB freeB).induce (cluster hatA hatB)).Reachable
        hub ⟨.inr (some p),True.intro⟩ := by
    apply SimpleGraph.Adj.reachable
    cases p <;> trivial
  have reaches (v : cluster hatA hatB) :
      ((graph H a b hatA freeA hatB freeB).induce (cluster hatA hatB)).Reachable hub v := by
    rcases v with ⟨v | p,inside⟩
    · obtain ⟨q,edge⟩ := attached v inside
      exact (petal q).trans
        (show ((graph H a b hatA freeA hatB freeB).induce (cluster hatA hatB)).Adj
          ⟨.inr (some q),True.intro⟩ ⟨.inl v,inside⟩ from edge.symm).reachable
    · cases p with
      | none => exact .refl _
      | some p => exact petal p
  exact {nonempty := ⟨hub⟩,preconnected := fun u v => (reaches u).symm.trans (reaches v)}

theorem strict_darts [Finite V] (positive : 0 < m + n) :
    Nat.card {d : (graph H a b hatA freeA hatB freeB).Dart //
      QuotientDartGeometry.keep (quotient hatA hatB) d} <
        Nat.card (graph H a b hatA freeA hatB freeB).Dart := by
  have exists_petal : Nonempty (Petal m ⊕ Petal n) := by
    by_cases left : 0 < m
    · exact ⟨.inl (⟨0,left⟩,false)⟩
    · have right : 0 < n := by omega
      exact ⟨.inr (⟨0,right⟩,false)⟩
  obtain ⟨p⟩ := exists_petal
  have adjacent : (graph H a b hatA freeA hatB freeB).Adj (.inr none) (.inr (some p)) := by
    cases p <;> trivial
  let edge : (graph H a b hatA freeA hatB freeB).Dart := ⟨(.inr none,.inr (some p)),adjacent⟩
  apply QuotientDartGeometry.strict_darts (quotient hatA hatB) edge
  exact (SingleClusterQuotient.quotient_inside (cluster hatA hatB)
    (show (.inr none : TwoTipPairedFan.Vertex V m n) ∈ cluster hatA hatB from True.intro)).trans
    (SingleClusterQuotient.quotient_inside (cluster hatA hatB)
      (show (.inr (some p) : TwoTipPairedFan.Vertex V m n) ∈ cluster hatA hatB
        from True.intro)).symm

end
end FourColor.TwoTipFanQuotient
