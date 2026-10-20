import MettapediaFourColor.JointWheelExterior
import MettapediaFourColor.QuotientRegionCounts

/-!
# Exact vertex and dart partitions for a batch of wheel clusters

The separated connected fibres are counted once each. Every removed dart
belongs to exactly one fibre; all other darts are retained literally.
These are partitions of actual vertices and darts, including parallel
surviving edges, without a colouring enumeration.
-/

namespace FourColor.JointWheelRegionCounts

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient JointWheelExterior
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

universe u v

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)

theorem hubs_injective : Function.Injective
    (fun i => quotient P separated (P i).hub) := by
  intro i j same
  exact index_eq_of_cluster P separated (P i).hub_mem_cluster
    ((quotient_eq_hub_iff P separated j _).mp same)

def vertexPartition : ((Σ i, (P i).cluster) ⊕ outside P) ≃ V :=
  Equiv.ofBijective (Sum.elim (fun x => x.2.val) Subtype.val) (by
    constructor
    · rintro (⟨i, x⟩ | x) (⟨j, y⟩ | y) same
      · change x.val = y.val at same
        have equal : i = j := index_eq_of_cluster P separated x.property
          (by rw [same]; exact y.property)
        subst j
        exact congrArg Sum.inl (congrArg (Sigma.mk i) (Subtype.ext same))
      · change x.val = y.val at same
        exact (y.property i (by rw [← same]; exact x.property)).elim
      · change x.val = y.val at same
        exact (x.property j (by rw [same]; exact y.property)).elim
      · exact congrArg Sum.inr (Subtype.ext same)
    · intro x
      by_cases member : ∃ i, x ∈ (P i).cluster
      · obtain ⟨i, hi⟩ := member
        exact ⟨.inl ⟨i, ⟨x, hi⟩⟩, rfl⟩
      · exact ⟨.inr ⟨x, by simpa only [outside, Set.mem_ofPred_eq, not_exists] using member⟩,
          rfl⟩)

def labelPartition : (I ⊕ outside P) ≃ Vertex P separated :=
  Equiv.ofBijective
    (Sum.elim (fun i => quotient P separated (P i).hub)
      (fun x => quotient P separated x.val)) (by
    constructor
    · rintro (i | x) (j | y) same
      · exact congrArg Sum.inl (hubs_injective P separated same)
      · exact (y.property i ((quotient_eq_hub_iff P separated i _).mp same.symm)).elim
      · exact (x.property j ((quotient_eq_hub_iff P separated j _).mp same)).elim
      · exact congrArg Sum.inr (Subtype.ext (singleton_fibre P separated x.property same))
    · intro w
      obtain ⟨x, rfl⟩ := quotient_surjective P separated w
      by_cases member : ∃ i, x ∈ (P i).cluster
      · obtain ⟨i, hi⟩ := member
        exact ⟨.inl i, ((quotient_eq_hub_iff P separated i x).mpr hi).symm⟩
      · exact ⟨.inr ⟨x, by simpa only [outside, Set.mem_ofPred_eq, not_exists] using member⟩,
          rfl⟩)

theorem vertex_count [Finite V] [Fintype I] :
    Nat.card (Vertex P separated) + ∑ i, Nat.card (P i).cluster =
      Nat.card V + Fintype.card I := by
  have vertices := Nat.card_congr (vertexPartition P separated)
  have labels := Nat.card_congr (labelPartition P separated)
  simp only [Nat.card_sum, Nat.card_sigma, Nat.card_eq_fintype_card (α := I)] at vertices labels
  omega

theorem not_kept_iff (d : G.Dart) :
    ¬ QuotientDartGeometry.keep (quotient P separated) d ↔
      ∃ i, d.fst ∈ (P i).cluster ∧ d.snd ∈ (P i).cluster := by
  constructor
  · intro removed
    rcases (quotient_eq P separated).mp (not_ne_iff.mp removed) with same | member
    · exact (d.adj.ne same).elim
    · exact member
  · rintro ⟨i, hx, hy⟩ live
    exact live ((quotient_eq P separated).mpr (Or.inr ⟨i, hx, hy⟩))

def removedDartPartition : (Σ i, (G.induce (P i).cluster).Dart) ≃
    {d : G.Dart // ¬ QuotientDartGeometry.keep (quotient P separated) d} :=
  Equiv.ofBijective (fun x =>
    ⟨⟨(x.2.fst.val, x.2.snd.val), x.2.adj⟩,
      (not_kept_iff P separated _).mpr ⟨x.1, x.2.fst.property, x.2.snd.property⟩⟩) (by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ same
      have first : a.fst.val = b.fst.val := congrArg (fun x => x.val.fst) same
      have last : a.snd.val = b.snd.val := congrArg (fun x => x.val.snd) same
      have equal : i = j := index_eq_of_cluster P separated a.fst.property
        (first ▸ b.fst.property)
      subst j
      apply congrArg (Sigma.mk i)
      apply SimpleGraph.Dart.ext
      exact Prod.ext (Subtype.ext first) (Subtype.ext last)
    · rintro ⟨d, removed⟩
      obtain ⟨i, hx, hy⟩ := (not_kept_iff P separated d).mp removed
      exact ⟨⟨i, ⟨(⟨d.fst, hx⟩, ⟨d.snd, hy⟩), d.adj⟩⟩, rfl⟩)

/-- Every erased dart belongs to a unique actual cluster. Thus the
removed-dart contributions add exactly, rather than only giving descent. -/
theorem dart_count [Finite V] [Fintype I] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} +
      ∑ i, Nat.card (G.induce (P i).cluster).Dart = Nat.card G.Dart := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have partition := Nat.card_congr
    (Equiv.sumCompl (QuotientDartGeometry.keep (G := G) (quotient P separated)))
  have internal := Nat.card_congr (removedDartPartition P separated)
  have partition' : Nat.card {d : G.Dart //
      QuotientDartGeometry.keep (quotient P separated) d} +
      Nat.card {d : G.Dart // ¬ QuotientDartGeometry.keep (quotient P separated) d} =
      Nat.card G.Dart := by
    simpa only [Nat.card_sum] using partition
  rw [Nat.card_sigma] at internal
  omega

variable [Finite V] [Fintype I] (rotation : SimpleGraphDartRotation.Data G)
  (tri : Triangular rotation)

theorem edge_count :
    cycleCount (QuotientDartGeometry.carrier rotation tri (quotient P separated)).edge +
      ∑ i, Nat.card (G.induce (P i).cluster).edgeSet =
        cycleCount (QuotientDartGeometry.original rotation).edge := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have internal (i : I) : Nat.card (G.induce (P i).cluster).Dart =
      2 * Nat.card (G.induce (P i).cluster).edgeSet := by
    have count := (G.induce (P i).cluster).dart_card_eq_twice_card_edges
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at count
    exact count
  have sum_internal : (∑ i, Nat.card (G.induce (P i).cluster).Dart) =
      2 * ∑ i, Nat.card (G.induce (P i).cluster).edgeSet := by
    simp_rw [internal]
    exact (Finset.mul_sum _ _ _).symm
  have vertices := dart_count P separated
  have original := (QuotientDartGeometry.original_plain rotation).card_eq
  have retained := (QuotientDartGeometry.plain rotation tri (quotient P separated)).card_eq
  omega

end
end FourColor.JointWheelRegionCounts
