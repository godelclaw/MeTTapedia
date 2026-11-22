import MettapediaFourColor.SingleSixAdjacentFanFrame
import MettapediaFourColor.StarClusterFacialDegree

/-!
# Exact degree at the retained six-valent tip

The exceptional tip has three consecutive neighbours in the cluster.
Exactly two original facial corners become digons, so normalization
changes its degree from six to four and supplies a low neighbour of the core.
-/
namespace FourColor.SingleSixAdjacentFanTips

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation EulerianSphere
open GoertzelV24FaceDualConnectedness
open SingleSixRimStars (A boundary extra turn)
open SingleSixAdjacentFanNormalization (operation K Form native)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "O" => operation rotation d cyclic arity tri five six sphere minimum degrees
local notation "cluster" => K rotation d cyclic arity tri five six sphere minimum degrees
local notation "R" => A rotation d (n := 2 * m + 1)
local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri
local notation "base" => EvenWheelBoundaryReading.base rotation d cyclic arity tri 0

private theorem boundary_zero_outside : B 0 ∉ cluster := by
  rintro (hub | ⟨p,same⟩ | ⟨i,same⟩)
  · exact SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six 0 hub
  · exact SingleSixRimStars.boundary_ne_rim rotation d cyclic arity tri
      five six sphere minimum 0 _ same
  · have index := SingleSixOuterRow.boundary_injective rotation d cyclic arity tri
      five six sphere minimum degrees same
    have value := congrArg Fin.val index
    change 2 * i.val + 1 = 0 at value
    omega

private theorem extra_outside : X ∉ cluster := by
  rintro (hub | ⟨p,same⟩ | ⟨i,same⟩)
  · exact SingleSixRimStars.extra_ne_hub rotation d cyclic arity tri six hub
  · exact SingleSixRimStars.extra_ne_rim rotation d cyclic arity tri
      five six sphere minimum _ same
  · exact SingleSixOuterExtra.distinct rotation d cyclic arity tri
      five six sphere minimum degrees _ same.symm

private theorem last_rim_inside : R (-1) ∈ cluster := by
  obtain ⟨p,index⟩ := SingleSixEvenWheelGeometry.rimSlot_covers m (-1) (by
    simp only [Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
    omega)
  have member := (O).petal_inside p
  change R (SingleSixEvenWheelGeometry.rimSlot p) ∈ cluster at member
  rwa [index] at member

private theorem last_hat_inside : B (-1) ∈ cluster := by
  have index : (⟨2 * (Fin.last (m + 2)).val + 1,by omega⟩ : Fin (2*m+6)) = -1 := by
    apply Fin.ext
    simp only [Fin.val_last,Fin.val_neg,Fin.val_one,one_ne_zero,ite_false]
    omega
  have member := (O).hat_inside ⟨Fin.last (m+2),rfl⟩
  change B ⟨2 * (Fin.last (m+2)).val + 1,by omega⟩ ∈ cluster at member
  rwa [index] at member

private theorem tip_star (i : Fin 6) :
    WheelNeighborhood.neighbor rotation base i ∈ cluster ↔
      i = 1 ∨ i = 2 ∨ i = 3 := by
  have first : (turn rotation d cyclic arity tri 0 0).snd = R 1 :=
    FiveRimAnnulus.zero rotation d cyclic arity tri 0
  have second := FiveRimAnnulus.one rotation d cyclic arity tri (0 : Fin (2*m+6))
  have third : (turn rotation d cyclic arity tri 0 2).snd = R (-1) := by
    simpa only [zero_sub] using FiveRimAnnulus.two rotation d cyclic arity tri (0 : Fin (2*m+6))
  have fourth : (turn rotation d cyclic arity tri 0 3).snd = B (-1) := by
    simpa only [zero_sub] using SingleSixRimStars.three rotation d cyclic arity tri five six 0
  have fifth : (turn rotation d cyclic arity tri 0 4).snd = X := rfl
  have sixth := (SingleSixRimStars.boundary_zero rotation d cyclic arity tri).symm
  fin_cases i
  · change (turn rotation d cyclic arity tri 0 0).snd ∈ cluster ↔ _
    rw [first]
    exact iff_of_false (O).start_outside (by decide)
  · change (turn rotation d cyclic arity tri 0 1).snd ∈ cluster ↔ _
    rw [second]
    exact iff_of_true (O).hub_inside (by decide)
  · change (turn rotation d cyclic arity tri 0 2).snd ∈ cluster ↔ _
    rw [third]
    exact iff_of_true
      (last_rim_inside rotation d cyclic arity tri five six sphere minimum degrees) (by decide)
  · change (turn rotation d cyclic arity tri 0 3).snd ∈ cluster ↔ _
    rw [fourth]
    exact iff_of_true
      (last_hat_inside rotation d cyclic arity tri five six sphere minimum degrees) (by decide)
  · change (turn rotation d cyclic arity tri 0 4).snd ∈ cluster ↔ _
    rw [fifth]
    exact iff_of_false
      (extra_outside rotation d cyclic arity tri five six sphere minimum degrees) (by decide)
  · change (turn rotation d cyclic arity tri 0 5).snd ∈ cluster ↔ _
    rw [sixth]
    exact iff_of_false
      (boundary_zero_outside rotation d cyclic arity tri five six sphere minimum degrees)
      (by decide)

theorem finish_digons :
    (SingleClusterFacialNormalization.digons rotation tri cluster (R 0)).card = 2 := by
  have account := StarClusterFacialDegree.count rotation base cyclic six tri cluster
    (show (base).fst ∉ cluster from (O).finish_outside)
  change (SingleClusterFacialNormalization.digons rotation tri cluster (R 0)).card =
    (StarClusterFacialDegree.losses rotation base (n := 1) cluster).card at account
  rw [account]
  have equal : StarClusterFacialDegree.losses rotation base (n := 1) cluster =
      ({2,3} : Finset (Fin 6)) := by
    ext i
    simp only [StarClusterFacialDegree.losses,Finset.mem_filter,Finset.mem_univ,true_and,
      tip_star rotation d cyclic arity tri five six sphere minimum degrees,
      Finset.mem_insert,Finset.mem_singleton]
    fin_cases i <;> decide
  rw [equal]
  decide

variable (N : Form rotation d cyclic arity tri five six sphere minimum degrees)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "Q" => SingleSixAdjacentFanNormalization.q rotation d cyclic arity tri
  five six sphere minimum degrees
local notation "L" => SingleSixAdjacentFanFrame.labels rotation d cyclic arity tri
  five six sphere minimum degrees N
local notation "c" => SingleSixAdjacentFanFrame.core rotation d cyclic arity tri
  five six sphere minimum degrees N

theorem four (outer point : N.Dart)
    (observed : Q (N.projection point).val.fst = Q (R 0)) :
    degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
      ((native rotation d cyclic arity tri five six sphere minimum degrees N outer).vertOf point)
      = 4 := by
  have account := SingleSixAdjacentFanFrame.balance rotation d cyclic arity tri
    five six sphere minimum degrees N outer point (R 0) (O).finish_outside observed
  rw [finish_digons rotation d cyclic arity tri five six sphere minimum degrees,six] at account
  omega

theorem low_neighbour (outer : N.Dart) : ∃ v,
    (rotationPrimalGraph (native rotation d cyclic arity tri five six sphere minimum degrees
      N outer)).Adj c v ∧
    degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer) v ≤ 4 := by
  let v := (L).symm (Q (R 0))
  have value : (L) v = Q (R 0) := Equiv.apply_symm_apply _ _
  have live : Q (R 0) ≠ none := fun same =>
    (O).finish_outside ((SingleClusterQuotient.quotient_none cluster (R 0)).mp same)
  refine ⟨v,?_,?_⟩
  · apply (NativeNormalizedLabels.adjacency N.toForm
      (And.right (SingleSixAdjacentFanNormalization.planar_and_faithful
        rotation d cyclic arity tri five six sphere minimum degrees)) outer _ _).mpr
    change (SingleSixAdjacentFanNormalization.Source rotation d cyclic arity tri
      five six sphere minimum degrees).Adj ((L) c) ((L) v)
    rw [SingleSixAdjacentFanFrame.label_core,value]
    have edge : G.Adj d.fst (R 0) := EvenWheelBoundaryReading.petal_adjacent rotation d _
    have hub : Q d.fst = none := (O).quotient_inside (O).hub_inside
    have different : Q d.fst ≠ Q (R 0) := by rw [hub]; exact live.symm
    have mapped := SimpleGraph.map_adj_apply' (f := Q) edge different
    change (G.map Q).Adj none (Q (R 0))
    simpa only [hub] using mapped
  · obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
    have observed : Q (N.projection point).val.fst = Q (R 0) :=
      (SingleSixAdjacentFanFrame.label_value rotation d cyclic arity tri
        five six sphere minimum degrees N outer point).symm.trans
        ((congrArg (L) atVertex).trans value)
    have exactDegree := four rotation d cyclic arity tri five six sphere minimum degrees
      N outer point observed
    change degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
      ⟦point⟧ = 4 at exactDegree
    rw [atVertex] at exactDegree
    omega

end
end FourColor.SingleSixAdjacentFanTips
