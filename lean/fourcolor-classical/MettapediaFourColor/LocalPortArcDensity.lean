import MettapediaFourColor.LocalPortArcRange

/-!
# Covering the map from the high vertices alone

A five on the rim has just two neighbours outside the wheel.
These are the vertices across its two rim edges. Adjacent fives
use the same vertex across their shared edge. Consequently the
hub and two rows of length d cover all the closed stars needed
at a high vertex of degree d.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def halo (y : V) : Finset V := Finset.univ.filter fun v =>
  v ∈ core G y ∨ ∃ x, G.Adj y x ∧ G.degree x = 5 ∧ G.Adj x v

theorem cover_high [DecidableEq V] (need : ∀ x, G.degree x = 5 → ∃ y, G.Adj x y ∧ 7 ≤ G.degree y)
    (low : ∀ v, 5 ≤ G.degree v) (missing : ¬ SixStarCounting.AllSixStar G) :
    Finset.univ ⊆ (high G).biUnion (halo G) := by
  intro v hv
  obtain ⟨x,hx,e⟩ := Finset.mem_biUnion.mp (SixStarCounting.cover G missing hv)
  have nx : G.degree x ≠ 6 := (Finset.mem_filter.mp hx).2
  have adj : v = x ∨ G.Adj x v :=
    (Finset.mem_insert.mp e).imp_right (G.mem_neighborFinset x v).mp
  by_cases five : G.degree x = 5
  · obtain ⟨y,xy,big⟩ := need x five
    refine Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,
      Finset.mem_filter.mpr ⟨hv,?_⟩⟩
    rcases adj with rfl|a
    · exact .inl (.inr xy.symm)
    exact .inr ⟨x,xy.symm,five,a⟩
  have big : 7 ≤ G.degree x := by have := low x; omega
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,
    Finset.mem_filter.mpr ⟨hv,.inl adj⟩⟩

variable {G} {R : Data G} (geo : WheelGeometricDomain.Data R)
include geo

theorem two_rows (y : V) (big : 7 ≤ G.degree y) :
    (halo G y).card ≤ 2 * G.degree y + 1 := by
  classical
  obtain ⟨z,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := y)).mp (by omega)
  let d : G.Dart := ⟨(y,z),e⟩
  let n := G.degree y - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree y)).symm
  let Y := Fan.before geo d deg
  let outer := Finset.univ.image Y
  let inner := insert y (G.neighborFinset y)
  have sub : halo G y ⊆ inner ∪ outer := by
    intro v hv
    by_cases close : v ∈ core G y
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr
        (Or.imp_right (G.mem_neighborFinset y v).mpr close))
    obtain ⟨x,yx,five,xv⟩ := (Finset.mem_filter.mp hv).2.resolve_left close
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg yx
    apply Finset.mem_union_right
    rcases Fan.thin geo d deg i five v close xv with a|a
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,a.symm⟩
    exact Finset.mem_image.mpr ⟨i+1,Finset.mem_univ _,a.symm⟩
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have inside : inner.card = G.degree y + 1 := by
    simp [inner,Finset.card_insert_of_notMem]
  have outside : outer.card ≤ n+5 := Finset.card_image_le.trans (by simp [Index])
  change G.degree y = n + 5 at deg
  omega

theorem cover_size (need : ∀ x, G.degree x = 5 → ∃ y, G.Adj x y ∧ 7 ≤ G.degree y)
    (missing : ¬ SixStarCounting.AllSixStar G) :
    Fintype.card V ≤ 2 * negativeCurvature G + 13 * highCount G := by
  classical
  have sub := cover_high G need geo.minimum_degree missing
  rw [← Finset.card_univ]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ y ∈ high G, (2 * (G.degree y - 6) + 13) := by
      refine Finset.sum_le_sum ?_
      intro y hy
      have h : 7 ≤ G.degree y := (Finset.mem_filter.mp hy).2
      have c := two_rows geo y h
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 13]
      rfl

end Budget
end
end FourColor.Augment.Local.Port.Wheel

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance arcDensityEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance arcDensityAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance arcDensityN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance arcDensityF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization

theorem density :
    Fintype.card (OrbitFace (original A small pt).toRotationSystem) + 72 ≤
      37 * highCount A small pt := by
  have c : Fintype.card (OrbitFace (original A small pt).toRotationSystem) ≤
      2 * negativeCurvature A small pt + 13 * highCount A small pt :=
    Budget.cover_size (Native.geometry (original A small pt) (native A small pt))
      (high_neighbour A small pt) (ReferenceSixStarSupply.no_all_six_star A small pt)
  have limit := curvature_limit A small pt
  omega

end
end FourColor.Augment.Local.Port.Wheel
