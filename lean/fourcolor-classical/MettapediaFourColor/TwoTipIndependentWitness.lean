import MettapediaFourColor.TwoTipIndependentNormalForm
import MettapediaFourColor.TwoTipOuterChord

/-!
# Complete witness reconstruction after identifying the two-tip cluster

Restore the two tips in the exterior with distinct colours, each avoiding
the core and its own extra. The first choice leaves a fourth-colour
option for the second. The actual tip stars account for every incident
edge, including a shared edge when the tips are adjacent. The two fans
reconstruct against this one complete exterior colouring.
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

private theorem around_tip : ∀ k : Fin 5, ∀ b : Bool,
    let j : Fin 10 := ⟨2 * k.val + 1,by have := k.isLt; omega⟩
    let i := if b then j else 0
    Rigid k.val i ∧ Rigid k.val (i - 1) := by
  unfold Rigid
  decide +kernel

private theorem tip_neighbours (b : Bool)
    (v : Ext) (edge : G.Adj (A (if b then t else 0)) v.val) :
    (∃ i, Rigid N.k i ∧ B i = v.val) ∨ v.val = extraAt N (if b then t else 0) ∨
      v.val = A (if b then 0 else t) := by
  let i := if b then t else 0
  obtain ⟨rightRigid,leftRigid⟩ := around_tip (kIndex N) b
  have other (j : Fin 10) (same : v.val = A j) : v.val = A (if b then 0 else t) := by
    by_cases first : j = 0
    · subst j
      cases b
      · exact (edge.ne same.symm).elim
      · exact same
    by_cases last : j = t
    · subst j
      cases b
      · exact same
      · exact (edge.ne same.symm).elim
    obtain ⟨p,read⟩ := TwoTipFourIndices.slot_covers N.k N.bound j first last
    exact (v.property.2 p (same.trans (congrArg A read.symm))).elim
  rcases MixedRimStars.six_neighbours R N.d N.sphere.cyclic N.arity tri i (tip_six N b)
      v.val edge with next | hub | back | left | middle | right
  · exact Or.inr (Or.inr (other _ next))
  · exact (v.property.1 hub).elim
  · exact Or.inr (Or.inr (other _ back))
  · exact Or.inl ⟨i - 1,leftRigid,left.symm⟩
  · exact Or.inr (Or.inl middle)
  · exact Or.inl ⟨i,rightRigid,right.symm⟩

private theorem spare : ∀ a b c : Color, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide +kernel

theorem reconstruct_of_independent (independent : Independent N)
    (field : (TwoTipIndependentNormalForm.graph N).Coloring Color) : G.Colorable 4 := by
  let first := TwoTipFourPorts.first R N.d N.k N.bound N.sphere.cyclic N.arity
  let second := TwoTipFourPorts.second R N.d N.k N.bound N.sphere.cyclic N.arity
  let hatsA := TwoTipFourPorts.hatA R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let hatsB := TwoTipFourPorts.hatB R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let freeA := TwoTipFourPorts.freeA R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  let freeB := TwoTipFourPorts.freeB R N.d N.k N.bound N.sphere.cyclic N.arity tri lower N.chordless
  obtain ⟨firstColour,firstCore,firstExtra,_⟩ :=
    spare (field none) (field (Q (extraAt N 0))) (field none)
  obtain ⟨secondColour,secondCore,secondExtra,different⟩ :=
    spare (field none) (field (Q (extraAt N t))) firstColour
  let read (v : Ext) : Color := if v.val = A 0 then firstColour
    else if v.val = A t then secondColour else field (Q v.val)
  have separation : A t ≠ A 0 := fun same =>
    TwoTipOuterIncidence.tip_nonzero N (TwoTipHatChordSupply.rim_injective N same)
  have readFirst (v : Ext) (same : v.val = A 0) : read v = firstColour := by
    simp [read,same]
  have readSecond (v : Ext) (same : v.val = A t) : read v = secondColour := by
    simp [read,same,separation]
  have readOff (v : Ext) (off : ¬ IsTip N v.val) : read v = field (Q v.val) := by
    simp only [read,ite_eq_right (fun eq => off (Or.inl eq)),
      ite_eq_right (fun eq => off (Or.inr eq))]
  have atHat (i : Fin 10) (rigid : Rigid N.k i) (v : Ext) (same : B i = v.val) :
      read v = field none := by
    rw [readOff v (same ▸ hat_not_tip N i),← same,
      SingleClusterQuotient.quotient_inside U (hat_inside N i rigid)]
  have tipEdge (b : Bool) (v : Ext) (edge : G.Adj (A (if b then t else 0)) v.val) :
      read v ≠ (if b then secondColour else firstColour) := by
    rcases tip_neighbours N b v edge with ⟨i,rigid,atI⟩ | atExtra | atOther
    · rw [atHat i rigid v atI]
      cases b
      · exact firstCore.symm
      · exact secondCore.symm
    · rw [readOff v (atExtra.symm ▸ extra_not_tip N b),atExtra]
      cases b
      · exact firstExtra.symm
      · exact secondExtra.symm
    · cases b
      · rw [readSecond v atOther]
        exact different
      · rw [readFirst v atOther]
        exact different.symm
  have tipProper (v w : Ext) (edge : (H).Adj v w) (atV : IsTip N v.val) :
      read w ≠ read v := by
    rcases atV with first | second
    · rw [readFirst v first]
      exact tipEdge false w (first ▸ edge)
    · rw [readSecond v second]
      exact tipEdge true w (second ▸ edge)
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
    rw [readOff v vTip,readOff w wTip]
    exact field.valid mapped)
  have firstValue : exterior first ≠ field none := by
    change read first ≠ field none
    rw [readFirst first rfl]
    exact firstCore
  have secondValue : exterior second ≠ field none := by
    change read second ≠ field none
    rw [readSecond second rfl]
    exact secondCore
  have colourA (i : Fin (N.k + 1)) : exterior (hatsA i) = field none := by
    by_cases zero : N.k = 0
    · have rigid : Rigid N.k 1 := by rw [zero]; exact Or.inr ⟨by decide,by decide⟩
      exact atHat 1 rigid _ (by simp [hatsA,TwoTipFourPorts.hatA,zero,TwoTipFourPorts.outer])
    let j : Fin 10 := ⟨2 * i.val,by have := i.isLt; have := N.bound; omega⟩
    have rigid : Rigid N.k j := Or.inl ⟨by have := i.isLt; change 2 * i.val ≤ _; omega,
      by simp [j]⟩
    exact atHat j rigid _ (TwoTipFourPorts.hatA_value R N.d N.k N.bound N.sphere.cyclic
      N.arity tri lower N.chordless (by omega) i).symm
  have colourB (i : Fin (4 - N.k + 1)) : exterior (hatsB i) = field none := by
    by_cases last : N.k = 4
    · have rigid : Rigid N.k 0 := by rw [last]; exact Or.inl ⟨by decide,by decide⟩
      exact atHat 0 rigid _ (by simp [hatsB,TwoTipFourPorts.hatB,last,TwoTipFourPorts.outer])
    let j : Fin 10 := ⟨2 * N.k + 1 + 2 * i.val,by have := i.isLt; have := N.bound; omega⟩
    have rigid : Rigid N.k j := Or.inr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩
    exact atHat j rigid _ (TwoTipFourPorts.hatB_value R N.d N.k N.bound N.sphere.cyclic
      N.arity tri lower N.chordless (by have := N.bound; omega) i).symm
  have distinctTips : exterior second ≠ exterior first := by
    change read second ≠ read first
    rw [readSecond second rfl,readFirst first rfl]
    exact different
  obtain ⟨whole,_,_⟩ := TwoTipPairedFan.reconstruct H second first hatsA freeA hatsB freeB
    exterior (field none) secondValue firstValue colourA colourB distinctTips
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let colour : G.Coloring Color := .mk (fun v => whole ((TwoTipFourRecognition.iso N).symm v))
    (fun edge => whole.valid ((TwoTipFourRecognition.iso N).symm.map_rel_iff.mpr edge))
  exact ⟨G.recolorOfEmbedding palette.toEmbedding colour⟩

theorem reconstruct (_positive : 1 ≤ N.k) (_proper : N.k ≤ 3) (independent : Independent N)
    (field : (TwoTipIndependentNormalForm.graph N).Coloring Color) : G.Colorable 4 :=
  reconstruct_of_independent N independent field

end
end FourColor.TwoTipIndependentWitness
