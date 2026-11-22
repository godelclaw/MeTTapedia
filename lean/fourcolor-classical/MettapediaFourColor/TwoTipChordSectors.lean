import MettapediaFourColor.TwoTipOuterChord

/-!
# Transport the chosen short sectors into the source rotation

The exterior chord turns lift across the actual induced - dart map. On an
ordinary port the two missing rim contacts are consecutive in the old
rotation. At a rim contact the exact facial star gives the other short
sector. Every equality relates actual darts.
-/
namespace FourColor.TwoTipChordSectors

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere
open TwoTipHatChordSupply (rim boundary NoFour)
open TwoTipOuterIncidence (slot kIndex circuit tip extraAt incidentBefore incidentAfter)
open TwoTipOuterDisk (keep cap cap_port data forward toBefore toAfter)
open TwoTipOuterChord (diskRotation dart)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (noFour : NoFour N)
  (distinct : extraAt N 0 ≠ extraAt N (tip N))

local notation "D" => diskRotation N
local notation "P" => circuit N
local notation "S" => cap N noFour distinct
local notation "lift" => InducedSphericalRotation.dartEmbedding G (keep N)
local notation "turn" => N.rotation.vertexRotation

section Outer
open DiskBoundaryChordExclusion (edge finish edge_source edge_target finish_source finish_target)

private theorem edge_value (a : Fin 12) : edge D S a = TwoTipOuterDisk.border N a := by
  apply TwoTipOuterChord.simple N
  · exact edge_source D S a
  · exact edge_target D S a

private theorem finish_value (a : Fin 12) : lift (finish D S a) = forward N a := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact congrArg Subtype.val (finish_source D S a)
  · exact congrArg Subtype.val (finish_target D S a)

include noFour distinct in
private theorem incoming (a : Fin 12) :
    ∀ t, (TwoTipOuterDisk.border N a).symm ≠ TwoTipOuterDisk.border N t := by
  intro t same
  have injective := TwoTipOuterIncidence.circuit_injective N noFour distinct
  have first : P (a - 1) = P t := congrArg (fun d : (D).D => d.fst.val) same
  have second : P a = P (t - 1) := congrArg (fun d : (D).D => d.snd.val) same
  exact (by decide +kernel : ∀ a t : Fin 12, a - 1 = t → a ≠ t - 1) a t
    (injective first) (injective second)

include noFour distinct in
private theorem chord_incoming (a b : Fin 12) (link : G.Adj (P a) (P b)) (span : b = a + 6) :
    ∀ t, (dart N noFour distinct a b link).symm ≠ TwoTipOuterDisk.border N t := by
  intro t same
  have injective := TwoTipOuterIncidence.circuit_injective N noFour distinct
  have atB : P b = P t := congrArg (fun d : (D).D => d.fst.val) same
  have atA : P a = P (t - 1) := congrArg (fun d : (D).D => d.snd.val) same
  rw [← injective atB,span] at atA
  exact (by decide +kernel : ∀ a : Fin 12, a ≠ (a + 6) - 1) a (injective atA)

theorem before_sector (a b : Fin 12) (link : G.Adj (P a) (P b))
    (first : (D).rho (edge D S a) = dart N noFour distinct a b link) :
    WheelNeighborhood.around N.rotation (toBefore N a) 2 =
      (⟨(P a,P b),link⟩ : G.Dart) := by
  have inner := TwoTipOuterDisk.surviving_step N noFour distinct (TwoTipOuterDisk.border N a).symm
    (incoming N noFour distinct a)
  have same : (D).phi (TwoTipOuterDisk.border N a).symm = dart N noFour distinct a b link := by
    change (D).rho (TwoTipOuterDisk.border N a) = _
    rwa [← edge_value N noFour distinct a]
  rw [same] at inner
  change (⟨(P a,P b),link⟩ : G.Dart) = turn (lift (TwoTipOuterDisk.border N a)) at inner
  simp only [WheelNeighborhood.around,pow_two,Perm.mul_apply,TwoTipOuterDisk.last_turn]
  exact inner.symm

theorem after_sector (a b : Fin 12) (link : G.Adj (P a) (P b)) (span : b = a + 6)
    (last : (D).rho (dart N noFour distinct a b link) = finish D S a) :
    WheelNeighborhood.around N.rotation (⟨(P a,P b),link⟩ : G.Dart) 2 = toAfter N a := by
  have inner := TwoTipOuterDisk.surviving_step N noFour distinct
    (dart N noFour distinct a b link).symm (chord_incoming N noFour distinct a b link span)
  have same : (D).phi (dart N noFour distinct a b link).symm = finish D S a := last
  rw [same,finish_value N noFour distinct a] at inner
  change forward N a = turn (⟨(P a,P b),link⟩ : G.Dart) at inner
  simp only [WheelNeighborhood.around,pow_two,Perm.mul_apply,← inner,
    TwoTipOuterDisk.first_turn]

end Outer

local notation "r" => rim N
local notation "B" => boundary N
local notation "hub" => N.d.fst
local notation "tri" => TwoTipFourRecognition.triangular N
local notation "around" => WheelNeighborhood.around N.rotation

theorem rim_outgoing (i : Fin 10) (a b : G.Dart)
    (atA : a.fst = r i ∧ a.snd = B i) (atB : b.fst = r i ∧ b.snd = hub) :
    around a 2 = b := by
  let root := FiveRimAnnulus.base N.rotation N.d N.sphere.cyclic N.arity tri i
  let bound := TwoTipFourRecognition.lower N
  have cap := MixedRimStars.last_corner N.rotation N.d N.sphere.cyclic N.arity tri bound i
  have step : turn a = root := by
    have read : a = ⟨(r i,B i),cap.1⟩ := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext atA.1 atA.2
    rw [read,cap.2.2]
    rfl
  have after : turn root = b := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact (N.rotation.vertexRotation_fst root).trans atB.1.symm
    · have atHub := FiveRimAnnulus.one N.rotation N.d N.sphere.cyclic N.arity tri i
      change (around root 1).snd = hub at atHub
      rw [WheelNeighborhood.around,pow_one] at atHub
      exact atHub.trans atB.2.symm
  simpa only [WheelNeighborhood.around,pow_two,Perm.mul_apply,step] using after

theorem rim_incoming (i : Fin 10) (a b : G.Dart)
    (atA : a.fst = r i ∧ a.snd = hub) (atB : b.fst = r i ∧ b.snd = B (i - 1)) :
    around a 2 = b := by
  let root := FiveRimAnnulus.base N.rotation N.d N.sphere.cyclic N.arity tri i
  have same : a = around root 1 := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (atA.1.trans (FiveRimAnnulus.source _ _ _ _ _ _ _).symm)
      (atA.2.trans (FiveRimAnnulus.one _ _ _ _ _ _).symm)
  rw [same]
  have steps : around (around root 1) 2 = around root 3 := by
    simp only [WheelNeighborhood.around,← Perm.mul_apply,← pow_add]
  rw [steps]
  apply SimpleGraph.Dart.ext
  exact Prod.ext ((FiveRimAnnulus.source _ _ _ _ _ _ _).trans atB.1.symm)
    ((MixedRimStars.three N.rotation N.d N.sphere.cyclic N.arity tri i).trans atB.2.symm)

end
end FourColor.TwoTipChordSectors
