import MettapediaFourColor.TwoTipFanQuotient
import MettapediaFourColor.QuotientDartColoring

/-!
# A faithful planar carrier consumes the joint two-tip repair

Connectedness of the actual cluster and its complement supplies exact
quotient node labels. The same literal retained-dart map is planar and
strictly smaller. Every complete colouring reconstructs both paths
against one final exterior after at most one physical exchange.
-/
namespace FourColor.TwoTipFanCarrier

open SimpleGraph Color PairedFanReconstruction TwoTipPairedFan TwoTipPairedFanRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} {H : SimpleGraph V}
  (a b : V)
  (hatA : Fin (m + 1) → V) (freeA : Fin m → V)
  (hatB : Fin (n + 1) → V) (freeB : Fin n → V)
  (rotation : Data (graph H a b hatA freeA hatB freeB)) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere (graph H a b hatA freeA hatB freeB) rotation)

abbrev K := TwoTipFanQuotient.cluster hatA hatB
abbrev q := TwoTipFanQuotient.quotient hatA hatB
abbrev Dart := SingleClusterCarrier.Dart (G := graph H a b hatA freeA hatB freeB) (K hatA hatB)
abbrev carrier := SingleClusterCarrier.carrier rotation tri (K hatA hatB)

variable (first_outside : a ∉ rigid hatA hatB)
  (attached : ∀ v ∈ rigid hatA hatB, ∃ p : Petal m ⊕ Petal n,
    (graph H a b hatA freeA hatB freeB).Adj (.inl v) (.inr (some p)))
  (outside : ((graph H a b hatA freeA hatB freeB).induce (K hatA hatB)ᶜ).Connected)

include sphere first_outside attached outside in
theorem planar_and_faithful : (carrier a b hatA freeA hatB freeB rotation tri).Planar ∧
    ∀ x y : Dart (H := H) a b hatA freeA hatB freeB,
      (carrier a b hatA freeA hatB freeB rotation tri).CNode x y ↔
        q hatA hatB x.val.fst = q hatA hatB y.val.fst :=
  SingleClusterCarrier.planar_and_faithful rotation tri sphere (K hatA hatB)
    (TwoTipFanQuotient.cluster_connected a b hatA freeA hatB freeB attached) outside
    ⟨.inr none,True.intro,.inl a,first_outside,Or.inl rfl⟩

include sphere first_outside attached outside in
theorem smaller_geometry (positive : 0 < m + n) :
    (carrier a b hatA freeA hatB freeB rotation tri).Planar ∧
      Nat.card (Dart (H := H) a b hatA freeA hatB freeB) <
        Nat.card (graph H a b hatA freeA hatB freeB).Dart :=
  ⟨(planar_and_faithful a b hatA freeA hatB freeB rotation tri sphere first_outside
    attached outside).1,TwoTipFanQuotient.strict_darts a b hatA freeA hatB freeB positive⟩

include sphere first_outside attached outside in
theorem reconstruct
    (independent : ∀ v ∈ rigid hatA hatB, ∀ w ∈ rigid hatA hatB, ¬ H.Adj v w)
    (different : a ≠ b) (second_outside : b ∉ rigid hatA hatB) (extra : V)
    (geometry : H.Adj a b ∨ ∀ w, H.Adj a w → w ∈ rigid hatA hatB ∨ w = extra)
    (field : Dart (H := H) a b hatA freeA hatB freeB → Color)
    (proper : (carrier a b hatA freeA hatB freeB rotation tri).GraphColoring field) :
    ∃ C : (TwoTipFanQuotient.source (H := H) a b hatA freeA hatB freeB).Coloring Color,
    ∃ D : H.Coloring Color,
    ∃ h : History (TwoTipFanQuotient.exteriorColor a b hatA freeA hatB freeB independent C) D,
      h.length ≤ 1 ∧
      (∀ x : Dart (H := H) a b hatA freeA hatB freeB, C (q hatA hatB x.val.fst) = field x) ∧
      ∃ F : (graph H a b hatA freeA hatB freeB).Coloring Color,
        (∀ v, F (.inl v) = D v) ∧ F (.inr none) = C none ∧
          ∀ v, v ≠ a → D v = TwoTipFanQuotient.exteriorColor
            a b hatA freeA hatB freeB independent C v := by
  have faithful := (planar_and_faithful a b hatA freeA hatB freeB rotation tri sphere
    first_outside attached outside).2
  let onto := SingleClusterCarrier.label_surjective rotation sphere (K hatA hatB)
    ⟨.inr none,True.intro,.inl a,first_outside,Or.inl rfl⟩
  let C := QuotientDartColoring.coloring rotation tri (q hatA hatB) onto
    (fun x y same => (faithful x y).mpr same) field proper
  obtain ⟨D,h,length,F,exterior,hub,unchanged⟩ := TwoTipFanQuotient.reconstruct
    a b hatA freeA hatB freeB independent different first_outside second_outside extra geometry C
  refine ⟨C,D,h,length,?_,F,exterior,hub,unchanged⟩
  intro x
  exact QuotientDartColoring.coloring_dart rotation tri (q hatA hatB) onto
    (fun x y same => (faithful x y).mpr same) field proper x

end
end FourColor.TwoTipFanCarrier
