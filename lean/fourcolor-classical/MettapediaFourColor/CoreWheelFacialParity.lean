import MettapediaFourColor.CoreWheelFacialNormalization
import MettapediaFourColor.CoreWheelFacialCounts
import MettapediaFourColor.NativeWheelCurvature
import MettapediaFourColor.NativeCoreParity

/-!
# Original source parity survives wheel normalization

Every retained vertex outside the wheel core loses exactly two incidences
if it is a free vertex, and zero otherwise. Its parity is therefore the
original parity. An original five/six sphere supplies at most twelve total
odd vertices outside the actual native core, including its low fringe.
-/
namespace FourColor.CoreWheelFacialParity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelFacialNormalization.Form rotation geometry d degree profile even)

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

theorem degree_loss (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer point : F.Dart) (v : V) (away : q v ≠ q (P).hub)
    (atVertex : q (F.projection point).val.fst = q v) :
    EulerianSphere.degree (NativeTriangularRealization.rotation F.toForm outer)
      ((NativeTriangularRealization.rotation F.toForm outer).vertOf point) +
      (if ∃ i, v = (P).free i then 2 else 0) = G.degree v := by
  have actual := CoreWheelFacialNormalization.native_degree
    rotation geometry d degree profile even F sphere outer point
  rw [atVertex] at actual
  have count : Nat.card {x : {e : G.Dart // QuotientDartGeometry.keep q e} //
      (H).face ((H).face ((H).face x)) = x ∧ q x.val.fst = q v} =
      (CoreWheelFacialCounts.triangles rotation geometry d degree profile even v).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => by
      simp only [CoreWheelFacialCounts.triangles,Finset.mem_filter,Finset.mem_univ,true_and])
  rw [count] at actual
  have partition := CoreWheelFacialCounts.partition rotation geometry d degree profile even v
  rw [← actual,CoreWheelFacialCounts.star_count
    rotation geometry d degree profile even v away] at partition
  by_cases free : ∃ i, v = (P).free i
  · obtain ⟨i,same⟩ := free
    have two := CoreWheelFacialCounts.free_digon_count rotation geometry d degree profile even i
    rw [← same] at two
    rw [two] at partition
    have found : ∃ j, v = (P).free j := ⟨i,same⟩
    simpa only [ite_eq_left found] using partition
  · have notFree : ∀ i, v ≠ (P).free i := fun i same => free ⟨i,same⟩
    rw [CoreWheelFacialCounts.no_free_digons rotation geometry d degree profile even v away notFree,
      Finset.card_empty] at partition
    simpa only [ite_eq_right free] using partition

theorem degree_parity (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer point : F.Dart) (v : V) (away : q v ≠ q (P).hub)
    (atVertex : q (F.projection point).val.fst = q v) :
    Odd (EulerianSphere.degree (NativeTriangularRealization.rotation F.toForm outer)
      ((NativeTriangularRealization.rotation F.toForm outer).vertOf point)) ↔ Odd (G.degree v) := by
  have loss := degree_loss rotation geometry d degree profile even F
    sphere outer point v away atVertex
  simp only [Nat.odd_iff]
  split_ifs at loss <;> omega

def originalVertex (v : Orbit F.map.node) : V :=
  (F.projection (Quotient.exists_rep v).choose).val.fst

theorem original_label (sphere : SphericalSixStarSupply.Sphere G rotation)
    (v : Orbit F.map.node) :
    NativeWheelCurvature.labels rotation geometry d degree profile even F.toForm sphere v =
      q (originalVertex rotation geometry d degree profile even F v) := by
  have source := (Quotient.exists_rep v).choose_spec
  exact (congrArg (NativeWheelCurvature.labels rotation geometry d degree profile even
    F.toForm sphere) source).symm

theorem original_injective (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Function.Injective (originalVertex rotation geometry d degree profile even F) := by
  intro v w same
  apply (NativeWheelCurvature.labels rotation geometry d degree profile even
    F.toForm sphere).injective
  rw [original_label,original_label,same]

theorem total_odd (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (outer : F.Dart) (core : Orbit F.map.node)
    (atCore : NativeWheelCurvature.labels rotation geometry d degree profile even
      F.toForm sphere core = q (P).hub) :
    (NativeCoreParity.oddOutside
      (NativeTriangularRealization.rotation F.toForm outer) core).card ≤ 12 := by
  let R := NativeTriangularRealization.rotation F.toForm outer
  let L := NativeWheelCurvature.labels rotation geometry d degree profile even F.toForm sphere
  let original := originalVertex rotation geometry d degree profile even F
  have bound : (NativeCoreParity.oddOutside R core).card ≤ (SixStarCounting.defects G).card := by
    apply Finset.card_le_card_of_injOn original
    · intro v member
      obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
      let point := (Quotient.exists_rep v).choose
      have representative : R.vertOf point = v := (Quotient.exists_rep v).choose_spec
      have outside : q (original v) ≠ q (P).hub := by
        intro same
        apply away
        apply L.injective
        rw [show L v = q (original v) from original_label
          rotation geometry d degree profile even F sphere v,same]
        exact atCore.symm
      have parity := degree_parity rotation geometry d degree profile even F sphere
        outer point (original v) outside rfl
      rw [representative] at parity
      have oldOdd := parity.mp odd
      have notSix : G.degree (original v) ≠ 6 := by
        intro six
        rw [six] at oldOdd
        exact (by decide : ¬ Odd 6) oldOdd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,notSix⟩
    · intro v _ w _ same
      exact original_injective rotation geometry d degree profile even F sphere same
  exact bound.trans_eq (SphericalSixStarSupply.defects_twelve G rotation sphere degrees)

end
end FourColor.CoreWheelFacialParity
