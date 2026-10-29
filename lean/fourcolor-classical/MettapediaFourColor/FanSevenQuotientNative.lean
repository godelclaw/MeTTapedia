import MettapediaFourColor.FanSevenCarrierRepair
import MettapediaFourColor.FanSevenOriginalConsumers
import MettapediaFourColor.IndependentVertexDeletion
import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.QuotientDartFieldLift

/-!
# Actual planar smaller fan maps on three native spheres

The original rows supply spherical geometry. Short walks through each
retained exterior prove connectedness. The same literal eight-vertex
cluster therefore has a planar faithful carrier with fewer actual darts,
and every complete carrier colouring reconstructs the original sphere.

These are actual consumers of the uniform operation, not a claim that
all ambient fan occurrences already supply the connected complement.
-/

namespace FourColor.FanSevenQuotientNative

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open FanSevenQuotient FanSevenOriginalConsumers
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def nativeTour : (j : Fin 3) → List (Fin (FanMixedPairNative.count j + 5))
  | 0 => [0,1,6,1,2,4,2,1,0]
  | 1 => [0,1,6,2,4,2,6,1,0]
  | 2 => [0,1,13,20,19,6,18,17,4,16,15,2,14,21,25,24,23,22,
          23,24,25,21,14,2,15,16,4,17,18,6,19,20,13,1,0]

def tour (j : Fin 3) := (nativeTour j).map (FanMixedPairNative.iso j).symm

theorem tour_checks : ∀ j : Fin 3,
    (tour j).IsChain (Model j).Adj ∧
      (∀ v ∈ tour j, v ∉ cluster (FanMixedPairNative.port j)) := by
  decide +kernel

theorem tour_covers (j : Fin 3) (v : Vertex (Fin (FanMixedPairNative.count j)) 2)
    (outside : v ∉ cluster (FanMixedPairNative.port j)) : v ∈ tour j := by
  have checked : ∀ (j : Fin 3) (v : Fin (FanMixedPairNative.count j + 5)),
      (FanMixedPairNative.iso j).symm v ∉ cluster (FanMixedPairNative.port j) →
        v ∈ nativeTour j := by decide +kernel
  have mem := checked j ((FanMixedPairNative.iso j) v)
      (by simpa only [(FanMixedPairNative.iso j).symm_apply_apply] using outside)
  exact List.mem_map.mpr ⟨(FanMixedPairNative.iso j) v,mem,
    (FanMixedPairNative.iso j).symm_apply_apply v⟩

theorem outside_connected (j : Fin 3) :
    ((Model j).induce (cluster (FanMixedPairNative.port j))ᶜ).Connected := by
  have checked := tour_checks j
  have root_kept : (FanMixedPairNative.iso j).symm 0 ∉ cluster (FanMixedPairNative.port j) := by
    exact (by decide +kernel : ∀ j : Fin 3,
      (FanMixedPairNative.iso j).symm 0 ∉ cluster (FanMixedPairNative.port j)) j
  let : Nonempty ↥((cluster (FanMixedPairNative.port j))ᶜ) :=
    ⟨⟨(FanMixedPairNative.iso j).symm 0,root_kept⟩⟩
  refine ⟨fun u v => ?_⟩
  exact IndependentVertexDeletion.list_reaches (Model j) (cluster (FanMixedPairNative.port j))ᶜ
    (tour j) checked.1 checked.2 u.val v.val (tour_covers j u u.property)
    (tour_covers j v v.property)

theorem independent : ∀ (j : Fin 3) (i k : Fin 3),
    ¬ (FanMixedPairNative.exterior j).Adj (FanMixedPairNative.port j (hats i))
      (FanMixedPairNative.port j (hats k)) := by decide +kernel

theorem sphere (j : Fin 3) : SphericalSixStarSupply.Sphere (Model j) (rotation j) := by
  apply TriangularRotationSphere.of_dart_count (rotation j) (triangular j) (connected j) (cyclic j)
  have counts := (rows j).dart_count
  rw [Nat.card_eq_fintype_card] at counts
  rw [counts]
  exact (by decide +kernel : ∀ j : Fin 3,
    (∑ v, ((rows j).star v).length) + 12 =
      6 * Fintype.card (Vertex (Fin (FanMixedPairNative.count j)) 2)) j

theorem injective (j : Fin 3) : Function.Injective (FanMixedPairNative.port j) :=
  fun _ _ eq => Fin.ext (congrArg (fun v : Fin (FanMixedPairNative.count j) => v.val) eq)

abbrev Carrier (j : Fin 3) := FanSevenCarrierRepair.carrier
  (FanMixedPairNative.port j) (rotation j) (triangular j)
abbrev KeptDart (j : Fin 3) := FanSevenCarrierRepair.Dart
  (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)

theorem smaller (j : Fin 3) :
    Hypermap.PlanarBridgelessPlainPrecubic (Carrier j).dual ∧
      Nat.card (KeptDart j) < Nat.card (Model j).Dart :=
  FanSevenCarrierRepair.smaller_admissible (FanMixedPairNative.port j)
    (rotation j) (triangular j) (sphere j) (injective j) (outside_connected j)

theorem retained_darts (j : Fin 3) : Nat.card (KeptDart j) = if j = 2 then 122 else 44 := by
  let e : KeptDart j ≃
      {d : (Model j).Dart // ¬ (d.fst ∈ cluster (FanMixedPairNative.port j) ∧
        d.snd ∈ cluster (FanMixedPairNative.port j))} :=
    Equiv.subtypeEquivRight (FanSevenQuotient.kept_iff (FanMixedPairNative.port j))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ j : Fin 3,
    Fintype.card {d : (Model j).Dart // ¬ (d.fst ∈ cluster (FanMixedPairNative.port j) ∧
      d.snd ∈ cluster (FanMixedPairNative.port j))} = if j = 2 then 122 else 44) j

theorem original_darts (j : Fin 3) : Nat.card (Model j).Dart = if j = 2 then 144 else 66 := by
  rw [(rows j).dart_count]
  exact (by decide +kernel : ∀ j : Fin 3,
    (∑ v, ((rows j).star v).length) = if j = 2 then 144 else 66) j

theorem source_vertices (j : Fin 3) :
    Nat.card (ReducedVertex (FanMixedPairNative.port j)) = if j = 2 then 19 else 6 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ j : Fin 3,
    Fintype.card (ReducedVertex (FanMixedPairNative.port j)) = if j = 2 then 19 else 6) j

/-- An arbitrary actual carrier field, not a hand-picked exterior, is
retained through the shared quotient before physical reconstruction. -/
theorem consumer (j : Fin 3) (k : KeptDart j → Color) (proper : (Carrier j).GraphColoring k) :
    ∃ C : (source (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)).Coloring Color,
      ∃ D : (FanMixedPairNative.exterior j).Coloring Color,
      ∃ h : History (exteriorColor (FanMixedPairNative.port j) (independent j) C) D,
      h.length ≤ 6 ∧ (∀ e : KeptDart j, C (quotient (FanMixedPairNative.port j) e.val.fst) = k e) ∧
      ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ w, F (FanMixedPairNative.encode j (.inl w)) = D w := by
  obtain ⟨C,D,h,len,read,F,same⟩ := FanSevenCarrierRepair.reconstruct
    (FanMixedPairNative.port j) (rotation j) (triangular j) (sphere j)
    (injective j) (outside_connected j) (independent j) (planar j) (hub_turns j)
    ((by decide +kernel : ∀ j i, (FanMixedPairNative.exterior j).Adj
      (FanMixedPairNative.port j i) (FanMixedPairNative.port j (i+1))) j) k proper
  let e := FanMixedPairNative.iso j
  refine ⟨C,D,h,len,read,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro w
  change F (e.symm (e (.inl w))) = D w
  rw [e.symm_apply_apply]
  exact same w

/-- The existing complete mixed field supplies a literal quotient field,
then an actual proper field on every retained dart. -/
def initialSource (j : Fin 3) :
    (source (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)).Coloring Color :=
  sourceOfExterior (FanMixedPairNative.port j) (FanMixedPairNative.initial j) 0
    (by rw [FanMixedPairNative.initial_boundary]; decide)
    (by rw [FanMixedPairNative.initial_boundary]; decide)
    (by rw [FanMixedPairNative.initial_boundary]; decide)
    (by intro i; rw [FanMixedPairNative.initial_boundary]; fin_cases i <;> decide)
    (by intro i; rw [FanMixedPairNative.initial_boundary]; fin_cases i <;> decide)

theorem initial_readback (j : Fin 3) (w : Fin (FanMixedPairNative.count j)) :
    exteriorColor (FanMixedPairNative.port j) (independent j) (initialSource j) w =
      FanMixedPairNative.initial j w :=
  sourceOfExterior_readback (FanMixedPairNative.port j) (independent j)
    (FanMixedPairNative.initial j) 0 _ _ _ _ _ w

def initialCarrier (j : Fin 3) : KeptDart j → Color :=
  QuotientDartFieldLift.value (quotient (FanMixedPairNative.port j)) (initialSource j)

theorem initialCarrier_proper (j : Fin 3) : (Carrier j).GraphColoring (initialCarrier j) :=
  QuotientDartFieldLift.proper (rotation j) (triangular j)
    (quotient (FanMixedPairNative.port j)) (initialSource j)

/-- These nonempty consumers start with the same complete fields used by
the physical native tests, now supplied through the actual smaller map. -/
theorem initial_consumer (j : Fin 3) :
    ∃ D : (FanMixedPairNative.exterior j).Coloring Color,
      ∃ h : History (FanMixedPairNative.initial j) D, h.length ≤ 6 ∧
      ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ w, F (FanMixedPairNative.encode j (.inl w)) = D w := by
  obtain ⟨C,D,h,len,read,F,same⟩ := consumer j (initialCarrier j) (initialCarrier_proper j)
  have eq : exteriorColor (FanMixedPairNative.port j) (independent j) C =
      FanMixedPairNative.initial j := by
    apply DFunLike.ext
    intro w
    obtain ⟨e,he⟩ := SingleClusterCarrier.label_surjective (rotation j) (sphere j)
      (cluster (FanMixedPairNative.port j))
      (crosses (FanMixedPairNative.port j) (injective j))
      (quotient (FanMixedPairNative.port j) (.inl w))
    change C (quotient (FanMixedPairNative.port j) (.inl w)) = FanMixedPairNative.initial j w
    calc
      _ = C (quotient (FanMixedPairNative.port j) e.val.fst) := congrArg C he.symm
      _ = initialCarrier j e := read e
      _ = initialSource j (quotient (FanMixedPairNative.port j) (.inl w)) :=
        congrArg (initialSource j) he
      _ = FanMixedPairNative.initial j w := initial_readback j w
  have transported : ∃ h : History (FanMixedPairNative.initial j) D, h.length ≤ 6 := by
    rw [← eq]
    exact ⟨h,len⟩
  obtain ⟨history,bound⟩ := transported
  exact ⟨D,history,bound,F,same⟩

end
end FourColor.FanSevenQuotientNative
