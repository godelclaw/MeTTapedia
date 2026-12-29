import MettapediaFourColor.StraightCreditGain
import MettapediaFourColor.ShortBoundaryFourChoices

/-!
# Large sets that can carry both independent choices and the Euler demand
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24RotationSystemPrimalFaceTransport GoertzelV24SimpleGraphTaitBridge
open L0NativeMinimumPerimeter
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem
variable (core : Core G)
local notation "H" => graph rotation sphere
local notation "N" => native rotation sphere
local notation "D" => data rotation sphere (low core)
local notation "P" => primalDartEquiv N (simple rotation sphere (low core))
local notation "RS" => Data.toRotationSystem H D
local notation "S" => graph_geometry rotation sphere (low core)
set_option synthInstance.maxSize 4096

open Augment.Local Augment.Local.Port.Height.Flood

open Straight.Surround

open Pay

/-- The same set of large vertices has to meet both tests. -/
def Carries (G : SimpleGraph V) (t : Finset V) :=
  684 ≤ Credit.capacity G t ∧ ∃ s ⊆ t, Separate G s ∧ 5 ≤ s.card

def Shortfall (G : SimpleGraph V) [G.LocallyFinite] :=
  ∀ t ⊆ LargeFaces G, ¬Carries G t

omit [DecidableEq V] in
theorem shortfall_of_light (light : Credit.Light G) : Shortfall G :=
  fun t sub both => (light t sub).not_ge both.1

omit [DecidableEq V] in
theorem shortfall_of_choices (limit : ChoiceLimit G 4) : Shortfall G := by
  rintro t sub ⟨_,s,small,ind,large⟩
  have := limit s (small.trans sub) ind
  omega

omit [DecidableEq V] in
theorem shortfall_kept {W : Type} [Fintype W] {K : SimpleGraph W} [K.LocallyFinite]
    (kept : KeepsLarge G K) (few : Shortfall G) : Shortfall K := by
  obtain ⟨j,bound,edge⟩ := kept
  intro t sub
  have large (x : W) (m : x ∈ t) : 7 ≤ (K.neighborSet x).ncard := by
    rw [ncardDegree]
    exact (Finset.mem_filter.mp (sub m)).2
  have s : t.map j ⊆ LargeFaces G := by
    intro x mem
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (bound _ (large y hy)).trans_eq (ncardDegree G _)⟩
  rintro ⟨mass,u,subu,ind,big⟩
  apply few _ s
  refine ⟨mass.trans (Credit.inherited j t ?_),u.map j,Finset.map_subset_map.mpr subu,?_,?_⟩
  · exact fun x mx y my => edge _ _ (large x mx) (large y my)
  · intro x hx y hy adj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact ind _ ha _ hb (edge _ _ (large _ (subu ha)) (large _ (subu hb)) adj)
  · rwa [Finset.card_map]

include sphere core in
theorem shortfall_reduced (cap : Capped G) (smaller : FewerWithEdges G)
    (choices : Shortfall G) : G.Colorable 4 := by
  have conn := six rotation sphere core cap
  have g := geometry_of_lower (D) (S) conn.1 (fun f => by
    obtain ⟨d,_,size⟩ := sizes rotation sphere core f
    exact (core.2.2.1 d.fst).trans_eq size.symm)
  apply original_colourable rotation sphere core
  apply (rotationSystemTaitColorable_iff_graphTaitColorable (D)).mpr
  obtain ⟨f,inj,deg⟩ := project_faces rotation sphere core (unique_edges (D) (S) g conn.1)
  let : (dual (D) (S)).LocallyFinite := fun v => perimeterNeighbours _ v
  have erase := @erase_map V _ G _ (dual (D) (S)) (fun v => perimeterNeighbours _ v)
    f inj deg (erasure_edges rotation sphere core smaller)
  have miss := shortfall_kept (faithful_stars f inj deg) choices _ (Finset.Subset.refl _)
  by_cases small : Credit.capacity (dual (D) (S)) (LargeFaces (dual (D) (S))) < 684
  · exact Straight.Sphere.low_credit_tait (D) (S) g conn erase small
  apply Straight.Sphere.four_choices_tait (D) (S) g conn erase
  intro u sub ind
  by_contra big
  exact miss ⟨le_of_not_gt small,u,sub,ind,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem shortfall_descent (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      (r : Data B), SphericalSixStarSupply.Sphere B r →
      Shortfall B → Nat.card B.Dart = n → B.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ B r geo light count
  have smaller : FewerWithEdges B := by
    intro U _ _ K t s lt kept
    exact ih _ (lt.trans_eq count) K t s (shortfall_kept kept light) rfl
  by_contra no
  have reduced := FourCycleDescent.core_edges r geo smaller.cut no
  have cap := caps_edges r geo reduced smaller.cut no
  exact no (shortfall_reduced r geo reduced cap smaller light)

include sphere in
theorem shortfall_colourable (light : Shortfall G) : G.Colorable 4 :=
  shortfall_descent _ G rotation sphere light rfl

include sphere in
theorem credit_colourable (light : Credit.Light G) : G.Colorable 4 :=
  shortfall_colourable rotation sphere (shortfall_of_light light)

include sphere in
theorem eleven_large_colourable (few : (LargeFaces G).card ≤ 11) : G.Colorable 4 :=
  credit_colourable rotation sphere (Credit.eleven few)

include sphere in
theorem twelve_linked_colourable (size : (LargeFaces G).card ≤ 12)
    (many : 3 ≤ ((LargeFaces G).filter (fun v => 3 ≤ largeDegree G v)).card) :
    G.Colorable 4 :=
  credit_colourable rotation sphere (Credit.linked size many)

include sphere in
theorem twelve_colourable (size : (LargeFaces G).card ≤ 12)
    (full : ¬Carries G (LargeFaces G)) : G.Colorable 4 := by
  apply shortfall_colourable rotation sphere
  intro t sub both
  have := Credit.max_capacity G t
  have := both.1
  have eq := Finset.eq_of_subset_of_card_le sub (show _ ≤ t.card by omega)
  exact full (eq ▸ both)

end
end FourColor.ShortBoundary
