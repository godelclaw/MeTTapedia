import MettapediaFourColor.TriangleFrontLocality
import MettapediaFourColor.FewEarMixedFanControl

/-!
# An edge neighbourhood selects the fourth colour in a two-ear child

The region consists of all neighbours of either endpoint of the core
edge 0–3. The same seed is used throughout. The two intermediate
equalities below check the actual restriction operation, and the final
sweep establishes both forced membership and existence.
-/
namespace FourColor.TriangleFrontEdgeZone
open SimpleGraph TriangleFront FewEarMixedFanControl
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private def row (v : V) : List V :=
  (MixedDiamondControlData.sourceStar ⟨v.val,by omega⟩).filterMap fun w =>
    if below : w.val < 25 then some ⟨w.val,below⟩ else none

private theorem edge (v x) (h : x ∈ row v) : graph.Adj v x := h

theorem pivot : graph.Adj 0 3 := by decide +kernel

def region : Finset V := ((row 0) ++ (row 3)).toFinset
def middle : Finset V := {1,2,5,7,11,13}
def sites : Finset V := {1,5,7,11,13}

theorem size : region.card = 12 ∧ middle.card = 6 ∧ sites.card = 5 := by decide +kernel

private def start (A : Finset V) (out : ∀ i, (![21, 18, 17] : Fin 3 → V) i ∉ A) :
    Seed graph A where
  vertex := ![21,18,17]
  kept := out
  triangle := by decide +kernel

def t₀ := start region (by decide +kernel)
def t₁ := start middle (by decide +kernel)
def t₂ := start sites (by decide +kernel)
def scans (n : ℕ) := (List.replicate n (List.finRange 25)).flatten

theorem first : Sweep.trim t₀ row (scans 2) = middle := by decide +kernel
theorem second : Sweep.trim t₁ row (scans 3) = sites := by decide +kernel

private theorem forced : ∀ v ∈ sites, Sweep.hit row (Sweep.run t₂ row (scans 6)) v := by
  decide +kernel

private theorem apart : Independent graph sites := by unfold Independent; decide +kernel

private def finalState := Sweep.run t₂ row (scans 6)

private theorem checked : (¬ Clash t₂) ∧ (¬ Residue t₂) ∧ ∀ v, v ∉ sites → Lit t₂ v :=
  Sweep.complete t₂ row edge (scans 6)
    (by change ∀ v, v ∉ sites → (finalState.lookup v).isSome = true
        decide +kernel)
    (by change ∀ x y, x ∉ sites → y ∉ sites → graph.Adj x y →
          finalState.lookup x ≠ finalState.lookup y
        decide +kernel)

theorem selected (X : Finset V) : Supports graph X ∧ X ⊆ region ↔ X = sites := by
  constructor
  · rintro ⟨possible,inside⟩
    have a := (Sweep.trim_iff t₀ row (scans 2) edge possible).mp inside
    rw [first] at a
    have b := (Sweep.trim_iff t₁ row (scans 3) edge possible).mp a
    rw [second] at b
    exact Sweep.unique_support t₂ row (scans 6) edge possible b forced
  · rintro rfl
    exact ⟨⟨apart,retained t₂ checked.1 checked.2.1⟩,by decide +kernel⟩

theorem advances : ¬ Stalled graph := by
  intro stall
  exact (stall sites apart
    ⟨⟨(1,0),by decide +kernel⟩,by change (1 : V) ∈ sites; decide +kernel⟩ t₂).elim
    checked.1 checked.2.1

private def ears : Finset (Fin 27) := {25,26}

private def down (v : Fin 27) : V := ⟨v.val % 25,by omega⟩

private theorem to_child (x y : Fin 27) (ax : x ∉ ears) (ay : y ∉ ears)
    (e : sourceGraph.Adj x y) : graph.Adj (down x) (down y) :=
  (by decide +kernel : ∀ a b : Fin 27, a ∉ ears → b ∉ ears → sourceGraph.Adj a b →
    graph.Adj (down a) (down b)) x y ax ay e

theorem parent :
    ∃ (C : (Outside graph sites).Coloring (Fin 3)) (full : sourceGraph.Coloring (Fin 4)),
      (∀ v : ↥(↑sites : Set V)ᶜ, full ⟨v.val.val,by omega⟩ = (C v).castSucc) ∧
      (∀ v ∈ sites, full ⟨v.val,by omega⟩ = 3) := by
  obtain ⟨⟨independent,⟨C⟩⟩,_⟩ := (selected sites).mpr rfl
  let child := IndependentThreeColourExtension.reconstruct graph ↑sites independent C
  have three : ∀ v ∈ ears, EulerianSphere.degree sourceMap v = 3 := by
    intro v hv
    rw [EulerianSimpleColouring.degree]
    rw [sourceGraph.degree_instance_independent v _ _,MixedDiamondControlSource.degree_length]
    exact (by decide +kernel : ∀ w ∈ ears,
      (MixedDiamondControlData.sourceStar w).length = 3) v hv
  have apartEars : ∀ u ∈ ears, ∀ v ∈ ears, ¬ (rotationPrimalGraph sourceMap).Adj u v := by
    rw [EulerianSimpleColouring.primal]
    decide +kernel
  obtain ⟨F⟩ := NativeEarBatch.supplied sourceMap ears
    (EulerianSphere.ofSimple MixedDiamondControlSource.rotation MixedDiamondControlSource.sphere)
    three apartEars
  let chart (x : Fin 27) : V := ⟨x.val % 25,by omega⟩
  let inside : (rotationPrimalGraph F.map).Coloring (Fin 4) :=
    .mk (fun v => child (chart (F.vertexMap v))) (by
      intro a b e
      apply child.valid
      apply to_child _ _ (F.survives a) (F.survives b)
      have old := (F.adjacency a b).mp e
      rw [EulerianSimpleColouring.primal] at old
      exact old)
  obtain ⟨whole,preserves⟩ := F.reconstruct inside
  let full : sourceGraph.Coloring (Fin 4) := .mk whole (by
    intro a b edge
    apply whole.valid
    rw [EulerianSimpleColouring.primal]
    exact edge)
  have readback (v : V) : full ⟨v.val,by omega⟩ = child v := by
    let x : Fin 27 := ⟨v.val,by omega⟩
    have away : x ∉ ears := by
      exact (by decide +kernel : ∀ w : Fin 27, w.val < 25 → w ∉ ears) x v.isLt
    obtain ⟨z,eq⟩ := F.covers x away
    change whole x = _
    rw [← eq,preserves]
    change child (chart (F.vertexMap z)) = _
    rw [eq,show chart x = v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
  exact ⟨C,full,fun v => (readback v.val).trans
    (IndependentThreeColourExtension.value_kept graph ↑sites C v),
    fun v h => (readback v).trans
      (IndependentThreeColourExtension.value_removed graph ↑sites C h)⟩

private def targets : List V := [1,2,4,5,6,9,10,11,12,14,16,17,18,19]

private def wheel (v : V) (i : Fin 5) : V := (row v).getD i.val v

/-- A single closed star always misses some entire pentagonal wheel. -/
theorem no_single (u : V) {X : Finset V} (possible : Supports graph X) :
    ¬ (↑X : Set V) ⊆ TriangleFront.ball graph u := by
  intro inside
  have far : ∀ a : V, ∃ v ∈ targets, ∀ x : V, (x = v ∨ graph.Adj v x) →
      ¬ (x = a ∨ graph.Adj a x) := by decide +kernel
  obtain ⟨v,hv,away⟩ := far u
  have spokes := (by decide +kernel :
    ∀ a ∈ targets, ∀ i, graph.Adj a (wheel a i)) v hv
  have rim := (by decide +kernel :
    ∀ a ∈ targets, ∀ i, graph.Adj (wheel a i) (wheel a (i + 1))) v hv
  obtain ⟨x,hx,near⟩ := pentagon_hit possible v (wheel v) spokes rim
  exact away x near (inside hx)

theorem sharp :
    Localized graph (TriangleFront.ball graph 0 ∪ TriangleFront.ball graph 3) ∧
      ∀ a, ¬ Localized graph (TriangleFront.ball graph a) := by
  constructor
  · have eq : TriangleFront.ball graph 0 ∪ TriangleFront.ball graph 3 = (↑region : Set V) := by
      ext x
      simp only [TriangleFront.ball,Set.mem_union,Set.mem_ofPred_eq,region,Finset.mem_coe,
        List.mem_toFinset,List.mem_append]
      change (x = 0 ∨ graph.Adj 0 x) ∨ (x = 3 ∨ graph.Adj 3 x) ↔
        graph.Adj 0 x ∨ graph.Adj 3 x
      have e := pivot
      grind [SimpleGraph.Adj.symm]
    rw [eq,localized_iff]
    obtain ⟨possible,sub⟩ := (selected sites).mpr rfl
    exact ⟨sites,possible,fun _ h => sub h⟩
  · intro a h
    obtain ⟨X,possible,inside⟩ := (localized_iff _).mp h
    exact no_single a possible inside

end FourColor.TriangleFrontEdgeZone
