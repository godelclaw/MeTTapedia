import MettapediaFourColor.JointWheelExterior
import MettapediaFourColor.QuotientExteriorOrbits

/-!
# Connectedness of the actual simultaneous retained-dart carrier

When distinct contracted clusters are not adjacent, every retained edge
has an endpoint in the common exterior. To prove connectedness, all
contracted labels may temporarily be forgotten: this changes no retained
dart or permutation. The actual joint quotient and its distinct labels
remain the operation used for colouring and reconstruction.
-/

namespace FourColor.TriangleFaceRestriction

theorem connected_congr {D : Type*} (H : Hypermap D) (plain : H.Plain)
    (tri : ∀ d, H.face (H.face (H.face d)) = d) (a b : D → Prop)
    (ca : ∀ d, a d → a (H.edge d)) (cb : ∀ d, b d → b (H.edge d))
    (same : a = b) (connected : (map a H plain ca tri).Connected) :
    (map b H plain cb tri).Connected := by
  subst b
  exact connected

end FourColor.TriangleFaceRestriction

namespace FourColor.JointWheelCarrierConnected

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient JointWheelExterior
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

universe u v

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)

def exteriorLabel (x : V) : Option (outside P) :=
  if live : x ∈ outside P then some ⟨x, live⟩ else none

theorem exteriorLabel_ne_none (x : V) : exteriorLabel P x ≠ none ↔ x ∈ outside P := by
  simp only [exteriorLabel]
  split <;> simp_all

theorem exteriorLabel_single {x y : V} (live : exteriorLabel P x ≠ none)
    (same : exteriorLabel P x = exteriorLabel P y) : x = y := by
  have hx := (exteriorLabel_ne_none P x).mp live
  have hy := (exteriorLabel_ne_none P y).mp (same ▸ live)
  simp only [exteriorLabel, dite_eq_left hx, dite_eq_left hy] at same
  exact congrArg Subtype.val (Option.some.inj same)

theorem kept_iff (apart : NoCross P) (d : G.Dart) :
    QuotientDartGeometry.keep (exteriorLabel P) d ↔
      QuotientDartGeometry.keep (quotient P separated) d := by
  constructor
  · intro live equal
    rcases (quotient_eq P separated).mp equal with equal | ⟨i, first, second⟩
    · exact d.adj.ne equal
    · have hx : d.fst ∉ outside P := fun h => h i first
      have hy : d.snd ∉ outside P := fun h => h i second
      exact live (by simp only [exteriorLabel, dite_eq_right hx, dite_eq_right hy])
  · intro live equal
    have hx : d.fst ∉ outside P := by
      intro outside
      exact d.adj.ne (exteriorLabel_single P
        ((exteriorLabel_ne_none P _).mpr outside) equal)
    have hy : d.snd ∉ outside P := by
      intro outside
      exact d.adj.ne (exteriorLabel_single P
        ((exteriorLabel_ne_none P _).mpr outside) equal.symm).symm
    obtain ⟨i, hi⟩ : ∃ i, d.fst ∈ (P i).cluster := by
      simpa only [outside, Set.mem_ofPred_eq, not_forall, not_not] using hx
    obtain ⟨j, hj⟩ : ∃ j, d.snd ∈ (P j).cluster := by
      simpa only [outside, Set.mem_ofPred_eq, not_forall, not_not] using hy
    by_cases same : i = j
    · subst j
      exact live ((quotient_eq P separated).mpr (Or.inr ⟨i, hi, hj⟩))
    · exact apart i j same d.fst hi d.snd hj d.adj

theorem kept_eq (apart : NoCross P) :
    QuotientDartGeometry.keep (G := G) (exteriorLabel P) =
      QuotientDartGeometry.keep (quotient P separated) :=
  funext fun d => propext (kept_iff P separated apart d)

variable [Finite V] (rotation : SimpleGraphDartRotation.Data G)
  (tri : Triangular rotation)

omit [Finite V] in
theorem nonempty (i : I) : Nonempty
    {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} := by
  let d : G.Dart := ⟨((P i).petal 0, (P i).free 0), (P i).free_adj 0⟩
  refine ⟨⟨d, ?_⟩⟩
  change quotient P separated ((P i).petal 0) ≠ quotient P separated ((P i).free 0)
  rw [quotient_petal]
  exact (quotient_free_ne_hub P separated i 0).symm

/-- The original outside stars and actual common-exterior paths connect
the simultaneous carrier. No contracted node is presumed to be faithful. -/
theorem connected (apart : NoCross P) (cyclic : rotation.IsVertexwiseCyclic)
    (exterior : (G.induce (outside P)).Connected)
    (inhabited : Nonempty {d : G.Dart //
      QuotientDartGeometry.keep (quotient P separated) d}) :
    (QuotientDartGeometry.carrier rotation tri (quotient P separated)).Connected := by
  have boundary : (G.induce {x | exteriorLabel P x ≠ none}).Connected := by
    have same : {x | exteriorLabel P x ≠ none} = outside P := by
      ext x; exact exteriorLabel_ne_none P x
    rw [same]
    exact exterior
  have witness : Nonempty {d : G.Dart //
      QuotientDartGeometry.keep (exteriorLabel P) d} := by
    obtain ⟨d, kept⟩ := inhabited
    exact ⟨⟨d, (kept_iff P separated apart d).mpr kept⟩⟩
  have result := QuotientExteriorOrbits.connected rotation tri (exteriorLabel P) none
    (fun live same => exteriorLabel_single P live same) cyclic boundary witness
  exact TriangleFaceRestriction.connected_congr
    (QuotientDartGeometry.original rotation) (QuotientDartGeometry.original_plain rotation)
    (QuotientDartGeometry.triangular rotation tri) _ _
    (QuotientDartGeometry.edge_closed rotation (exteriorLabel P))
    (QuotientDartGeometry.edge_closed rotation (quotient P separated))
    (kept_eq P separated apart) result

end
end FourColor.JointWheelCarrierConnected
