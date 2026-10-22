import MettapediaFourColor.CappedAnnulusCluster
import MettapediaFourColor.QuotientDartColoring

/-!
# Native planar cap reductions and complete carrier witnesses

The carrier keeps actual original darts, including parallel surviving
edges. Its one connected contraction fibre and connected exterior give
planarity and faithful quotient labels. Every complete carrier colouring
then supplies the actual normalized smaller graph and the cap repair.
-/

namespace FourColor.CappedAnnulus.CapCluster

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {A B : CapData} {M : CapMap A B} (S : CapCluster M)

abbrev LeftDart (right : CapData) (n : ℕ) :=
  SingleClusterCarrier.Dart (G := graph A right n) (S.leftCluster right n)
abbrev RightDart (left : CapData) (n : ℕ) :=
  SingleClusterCarrier.Dart (G := graph left A n) (S.rightCluster left n)
abbrev leftCarrier (right : CapData) (n : ℕ) :=
  SingleClusterCarrier.carrier (rotation A right n) (triangular A right n) (S.leftCluster right n)
abbrev rightCarrier (left : CapData) (n : ℕ) :=
  SingleClusterCarrier.carrier (rotation left A n) (triangular left A n) (S.rightCluster left n)

theorem left_admissible (right : CapData) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic (S.leftCarrier right n).dual := by
  have planar := (S.left_planar right n).1
  exact ⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless (rotation A right n)
      (triangular A right n) (SingleClusterQuotient.quotient (S.leftCluster right n)))⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain (rotation A right n)
        (triangular A right n) (SingleClusterQuotient.quotient (S.leftCluster right n)))⟩,
        QuotientDartGeometry.dual_precubic (rotation A right n) (triangular A right n)
          (SingleClusterQuotient.quotient (S.leftCluster right n))⟩

theorem right_admissible (left : CapData) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic (S.rightCarrier left n).dual := by
  have planar := (S.right_planar left n).1
  exact ⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless (rotation left A n)
      (triangular left A n) (SingleClusterQuotient.quotient (S.rightCluster left n)))⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain (rotation left A n)
        (triangular left A n) (SingleClusterQuotient.quotient (S.rightCluster left n)))⟩,
        QuotientDartGeometry.dual_precubic (rotation left A n) (triangular left A n)
          (SingleClusterQuotient.quotient (S.rightCluster left n))⟩

theorem left_strict_darts (right : CapData) (n : ℕ) (u v : Cap A)
    (edge : A.graph.Adj u v) (hu : u ∈ S.cluster) (hv : v ∈ S.cluster) :
    Nat.card (S.LeftDart right n) < Nat.card (graph A right n).Dart := by
  let d : (graph A right n).Dart := ⟨(.inl (.inl u),.inl (.inl v)),edge⟩
  apply QuotientDartGeometry.strict_darts (SingleClusterQuotient.quotient (S.leftCluster right n)) d
  exact (SingleClusterQuotient.quotient_inside (S.leftCluster right n) hu).trans
    (SingleClusterQuotient.quotient_inside (S.leftCluster right n) hv).symm

theorem right_strict_darts (left : CapData) (n : ℕ) (u v : Cap A)
    (edge : A.graph.Adj u v) (hu : u ∈ S.cluster) (hv : v ∈ S.cluster) :
    Nat.card (S.RightDart left n) < Nat.card (graph left A n).Dart := by
  let d : (graph left A n).Dart := ⟨(.inl (.inr u),.inl (.inr v)),edge⟩
  apply QuotientDartGeometry.strict_darts (SingleClusterQuotient.quotient (S.rightCluster left n)) d
  exact (SingleClusterQuotient.quotient_inside (S.rightCluster left n) hu).trans
    (SingleClusterQuotient.quotient_inside (S.rightCluster left n) hv).symm

theorem left_reconstruct (active : Set (Cap A))
    (unattached : ∀ v c, attach A false v c → v ∉ active) (repair : Repairs M active)
    (right : CapData) (n : ℕ) (k : S.LeftDart right n → Color)
    (proper : (S.leftCarrier right n).GraphColoring k) :
    ∃ field : (graph B right n).Coloring Color,
    ∃ full : (graph A right n).Coloring Color,
      (∀ d, field (leftProject M right n d.val.fst) = k d) ∧
      (∀ v, v ∉ leftActive active right n → full v = field (leftProject M right n v)) := by
  let Q := SingleClusterQuotient.quotient (S.leftCluster right n)
  have faithful := (S.left_planar right n).2
  let C := QuotientDartColoring.coloring (rotation A right n) (triangular A right n) Q
    (SingleClusterCarrier.label_surjective (rotation A right n) (sphere A right n)
      (S.leftCluster right n) (S.left_crosses right n))
    (fun a b same => (faithful a b).mpr same) k proper
  let field := C.comp (S.leftQuotientIso right n).symm.toHom
  have observed (v : Vertex A right n) : field (leftProject M right n v) = C (Q v) := by
    change C ((S.leftQuotientIso right n).symm (leftProject M right n v)) = _
    rw [← S.left_quotient_observation right n v]
    simp only [RelIso.symm_apply_apply,Q]
  obtain ⟨full,fixed⟩ := reconstruct_left M active unattached repair right n field
  refine ⟨field,full,?_,fixed⟩
  intro d
  exact (observed d.val.fst).trans
    (QuotientDartColoring.coloring_dart (rotation A right n) (triangular A right n) Q _ _ k proper d)

theorem right_reconstruct (active : Set (Cap A))
    (unattached : ∀ v c, attach A true v c → v ∉ active) (repair : Repairs M active)
    (left : CapData) (n : ℕ) (k : S.RightDart left n → Color)
    (proper : (S.rightCarrier left n).GraphColoring k) :
    ∃ field : (graph left B n).Coloring Color,
    ∃ full : (graph left A n).Coloring Color,
      (∀ d, field (rightProject M left n d.val.fst) = k d) ∧
      (∀ v, v ∉ rightActive active left n → full v = field (rightProject M left n v)) := by
  let Q := SingleClusterQuotient.quotient (S.rightCluster left n)
  have faithful := (S.right_planar left n).2
  let C := QuotientDartColoring.coloring (rotation left A n) (triangular left A n) Q
    (SingleClusterCarrier.label_surjective (rotation left A n) (sphere left A n)
      (S.rightCluster left n) (S.right_crosses left n))
    (fun a b same => (faithful a b).mpr same) k proper
  let field := C.comp (S.rightQuotientIso left n).symm.toHom
  have observed (v : Vertex left A n) : field (rightProject M left n v) = C (Q v) := by
    change C ((S.rightQuotientIso left n).symm (rightProject M left n v)) = _
    rw [← S.right_quotient_observation left n v]
    simp only [RelIso.symm_apply_apply,Q]
  obtain ⟨full,fixed⟩ := reconstruct_right M active unattached repair left n field
  refine ⟨field,full,?_,fixed⟩
  intro d
  exact (observed d.val.fst).trans
    (QuotientDartColoring.coloring_dart (rotation left A n) (triangular left A n) Q _ _ k proper d)

end
end FourColor.CappedAnnulus.CapCluster
