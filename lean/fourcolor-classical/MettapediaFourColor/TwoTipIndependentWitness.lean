import MettapediaFourColor.TwoTipIndependentNormalForm
import MettapediaFourColor.TwoTipOuterChord

/-!
# Complete witness reconstruction after identifying the two-tip cluster

Restore the two tips in the exterior with a shared colour avoiding the
core and both actual extras. The original tip stars supply all edges
incident to those tips. Every other exterior edge is checked in the
quotient or by independence of rigid hats. One existing Kempe exchange
then prepares the complete paired fan reconstruction.
-/
namespace FourColor.TwoTipIndependentWitness

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open TwoTipHatChordSupply (rim boundary Rigid)
open TwoTipOuterIncidence (circuit tip extraAt kIndex slot)
open TwoTipIndependentCluster (cluster Independent)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "R" => N.rotation
local notation "A" => rim N
local notation "B" => boundary N
local notation "t" => tip N
local notation "tri" => TwoTipFourRecognition.triangular N
local notation "lower" => TwoTipFourRecognition.lower N
local notation "Ext" => TwoTipFourPorts.Exterior R N.d N.k N.bound
local notation "H" => TwoTipFourPorts.graph R N.d N.k N.bound
local notation "U" => cluster N
local notation "Q" => SingleClusterQuotient.quotient U

def IsTip (v : V) : Prop := v = A 0 ∨ v = A t

private theorem hat_inside (i : Fin 10) (rigid : Rigid N.k i) : B i ∈ U := by
  obtain ⟨a,position⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) (.inl i)
  have read : circuit N a = B i := by
    simp only [circuit,position,TwoTipOuterIncidence.label,Sum.elim_inl]
  exact read ▸ TwoTipIndependentCluster.hat_inside N a
    (TwoTipOuterChord.rigid_position (kIndex N) a i position rigid)

private theorem hat_not_tip (i : Fin 10) : ¬ IsTip N (B i) := by
  rintro (first | second)
  · exact TwoTipHatChordSupply.boundary_ne_rim N i 0 first
  · exact TwoTipHatChordSupply.boundary_ne_rim N i t second

private theorem tip_six (b : Bool) : G.degree (A (if b then t else 0)) = 6 := by
  cases b
  · exact TwoTipOuterIncidence.first_six N
  · exact TwoTipOuterIncidence.second_six N

private theorem extra_not_tip (b : Bool) : ¬ IsTip N (extraAt N (if b then t else 0)) := by
  rintro (first | last)
  · exact MixedRimStars.extra_ne_rim R N.d N.sphere.cyclic N.arity tri N.chordless _ _
      (tip_six N b) first
  · exact MixedRimStars.extra_ne_rim R N.d N.sphere.cyclic N.arity tri N.chordless _ _
      (tip_six N b) last

private theorem cluster_hat (v : Ext) (inside : v.val ∈ U) (ordinary : ¬ IsTip N v.val) :
    ∃ i, Rigid N.k i ∧ B i = v.val := by
  rcases inside with rimOrHub | ⟨a,odd,atA⟩
  · have onRim : ∃ i, A i = v.val := by
      by_contra absent
      exact rimOrHub ((FiveRimOuterReturns.mem_keep R N.d (n := 5) v.val).mpr
        ⟨v.property.1,fun i same => absent ⟨i,same.symm⟩⟩)
    obtain ⟨i,atI⟩ := onRim
    have first : i ≠ 0 := fun same => ordinary (Or.inl (by rw [← atI,same]))
    have last : i ≠ t := fun same => ordinary (Or.inr (by rw [← atI,same]))
    obtain ⟨p,read⟩ := TwoTipFourIndices.slot_covers N.k N.bound i first last
    exact (v.property.2 p (atI.symm.trans (congrArg A read.symm))).elim
  · obtain ⟨i,atI,rigid⟩ := TwoTipIndependentCluster.slot_rigid N a odd
    exact ⟨i,rigid,atI.symm.trans atA⟩

private theorem around_tip : ∀ k : Fin 5, 1 ≤ k.val → k.val ≤ 3 → ∀ b : Bool,
    let j : Fin 10 := ⟨2 * k.val + 1,by have := k.isLt; omega⟩
    let i := if b then j else 0
    i + 1 ≠ 0 ∧ i + 1 ≠ j ∧ i - 1 ≠ 0 ∧ i - 1 ≠ j ∧
      Rigid k.val i ∧ Rigid k.val (i - 1) := by
  unfold Rigid
  decide +kernel

private theorem tip_neighbours (positive : 1 ≤ N.k) (proper : N.k ≤ 3) (b : Bool)
    (v : Ext) (edge : G.Adj (A (if b then t else 0)) v.val) :
    (∃ i, Rigid N.k i ∧ B i = v.val) ∨ v.val = extraAt N (if b then t else 0) := by
  let i := if b then t else 0
  obtain ⟨first,last,previous,previousLast,rightRigid,leftRigid⟩ :=
    around_tip (kIndex N) positive proper b
  have active (j : Fin 10) (first : j ≠ 0) (last : j ≠ t) (same : v.val = A j) : False := by
    obtain ⟨p,read⟩ := TwoTipFourIndices.slot_covers N.k N.bound j first last
    exact v.property.2 p (same.trans (congrArg A read.symm))
  rcases MixedRimStars.six_neighbours R N.d N.sphere.cyclic N.arity tri i (tip_six N b)
      v.val edge with next | hub | back | left | middle | right
  · exact (active _ first last next).elim
  · exact (v.property.1 hub).elim
  · exact (active _ previous previousLast back).elim
  · exact Or.inl ⟨i - 1,leftRigid,left.symm⟩
  · exact Or.inr middle
  · exact Or.inl ⟨i,rightRigid,right.symm⟩

private theorem spare : ∀ a b c : Color, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide +kernel

theorem reconstruct (positive : 1 ≤ N.k) (proper : N.k ≤ 3) (independent : Independent N)
    (field : (TwoTipIndependentNormalForm.graph N).Coloring Color) : G.Colorable 4 := by
  let first := TwoTipFourPorts.first R N.d N.k N.bound N.sphere.cyclic N.arity
  let second := TwoTipFourPorts.second R N.d N.k N.bound N.sphere.cyclic N.arity
  let hatsA := TwoTipFourPorts.hatA R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let hatsB := TwoTipFourPorts.hatB R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let freeA := TwoTipFourPorts.freeA R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let freeB := TwoTipFourPorts.freeB R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let extra := TwoTipFourPreparation.extra R N.d N.k N.bound N.sphere.cyclic N.arity
    tri N.chordless N.second_six
  obtain ⟨c,notCore,notFirst,notSecond⟩ := spare (field none) (field (Q (extraAt N 0)))
    (field (Q (extraAt N t)))
  let read (v : Ext) : Color := if IsTip N v.val then c else field (Q v.val)
  have atHat (i : Fin 10) (rigid : Rigid N.k i) (v : Ext) (same : B i = v.val) :
      read v = field none := by
    simp only [read,← same,ite_eq_right (hat_not_tip N i),
      SingleClusterQuotient.quotient_inside U (hat_inside N i rigid)]
  have tipEdge (b : Bool) (v : Ext) (edge : G.Adj (A (if b then t else 0)) v.val) :
      read v ≠ c := by
    rcases tip_neighbours N positive proper b v edge with ⟨i,rigid,atI⟩ | atExtra
    · rw [atHat i rigid v atI]
      exact notCore.symm
    · simp only [read,atExtra,ite_eq_right (extra_not_tip N b)]
      cases b
      · exact notFirst.symm
      · exact notSecond.symm
  have tipProper (v w : Ext) (edge : (H).Adj v w) (atV : IsTip N v.val) :
      read w ≠ read v := by
    have cValue : read v = c := by simp only [read,atV,ite_true]
    rw [cValue]
    rcases atV with first | second
    · exact tipEdge false w (first ▸ edge)
    · exact tipEdge true w (second ▸ edge)
  let exterior : (H).Coloring Color := .mk read (by
    intro v w edge
    by_cases vTip : IsTip N v.val
    · exact (tipProper v w edge vTip).symm
    by_cases wTip : IsTip N w.val
    · exact tipProper w v edge.symm wTip
    have different : Q v.val ≠ Q w.val := by
      intro same
      rcases (SingleClusterQuotient.quotient_eq U).mp same with equal | both
      · exact (show G.Adj v.val w.val from edge).ne equal
      · obtain ⟨i,rigidI,atI⟩ := cluster_hat N v both.1 vTip
        obtain ⟨j,rigidJ,atJ⟩ := cluster_hat N w both.2 wTip
        exact independent i j rigidI rigidJ
          (atI ▸ atJ ▸ (show G.Adj v.val w.val from edge))
    have mapped := SimpleGraph.map_adj_apply' (f := Q)
      (show G.Adj v.val w.val from edge) different
    simpa only [read,vTip,wTip,ite_false] using field.valid mapped)
  have firstValue : exterior first ≠ field none := by
    change read first ≠ field none
    simp only [read,ite_eq_left (show IsTip N first.val from Or.inl rfl)]
    exact notCore
  have secondValue : exterior second ≠ field none := by
    change read second ≠ field none
    simp only [read,ite_eq_left (show IsTip N second.val from Or.inr rfl)]
    exact notCore
  have colourA (i : Fin (N.k + 1)) : exterior (hatsA i) = field none := by
    let j : Fin 10 := ⟨2 * i.val,by have := i.isLt; have := N.bound; omega⟩
    have rigid : Rigid N.k j := Or.inl ⟨by have := i.isLt; change 2 * i.val ≤ _; omega,
      by simp [j]⟩
    exact atHat j rigid _ (TwoTipFourPorts.hatA_value R N.d N.k N.bound N.sphere.cyclic
      N.arity tri lower N.chordless (by omega) i).symm
  have colourB (i : Fin (4 - N.k + 1)) : exterior (hatsB i) = field none := by
    let j : Fin 10 := ⟨2 * N.k + 1 + 2 * i.val,by have := i.isLt; have := N.bound; omega⟩
    have rigid : Rigid N.k j := Or.inr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩
    exact atHat j rigid _ (TwoTipFourPorts.hatB_value R N.d N.k N.bound N.sphere.cyclic
      N.arity tri lower N.chordless (by omega) i).symm
  obtain ⟨_,_,_,whole,_⟩ := TwoTipPairedFanRepair.repair second first extra hatsA freeA hatsB freeB
    (TwoTipFourPreparation.tips_distinct R N.d N.k N.bound N.sphere.cyclic N.arity)
    (TwoTipFourPreparation.geometry R N.d N.k N.bound N.sphere.cyclic N.arity tri lower
      N.chordless N.second_six) exterior (field none) secondValue firstValue colourA colourB
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let colour : G.Coloring Color := .mk (fun v => whole ((TwoTipFourRecognition.iso N).symm v))
    (fun edge => whole.valid ((TwoTipFourRecognition.iso N).symm.map_rel_iff.mpr edge))
  exact ⟨G.recolorOfEmbedding palette.toEmbedding colour⟩

end
end FourColor.TwoTipIndependentWitness
