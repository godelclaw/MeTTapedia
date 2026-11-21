import MettapediaFourColor.NativeSourceFoldFibres
import MettapediaFourColor.OriginalOddAncestry
import MettapediaFourColor.OriginalLowOddAncestry
import MettapediaFourColor.NativeCoreFourSharedLoss

/-!
# A legal core four-fold creates an actual original-source leaf

The opposite vertex has no original neighbour in the old contracted core:
such an edge would contradict legality of the native opposite pair. In the
new core its only neighbour is the folded four-valent hub. This follows
from the exact source graph image and singleton exterior fibres, without
a colouring premise or a successful reconstruction hypothesis.

Consequently leaflessness cannot be preserved through ordinary four-folds.
An invariant restricted to a final saturated state remains a separate
question. With exact original parity the parent of the new leaf has
original degree six, rather than an assumed pentagonal degree.
-/
namespace FourColor.SourceFourFoldLeaf

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable

variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (legal : LegalPair R d)
  (G : SimpleGraph X) (q : X → V) (label : V → X)
  (readback : ∀ v, v ≠ neighbour R d 0 → q (label v) = v)
  (single : SourceConnectedFibres.SingleCore q (neighbour R d 0))
  (observed : G.map q = rotationPrimalGraph R)

local notation "c" => neighbour R d 0
local notation "h" => R.vertOf d
local notation "u" => neighbour R d 2
local notation "p" => vertexLabel R d legal
local notation "next" => p ∘ q

theorem core_fibre (v : V) : p v = p c ↔ Identified R d v := by
  constructor
  · intro same
    have values := congrArg Subtype.val same
    change EulerianFourStar.label R d v = EulerianFourStar.label R d c at values
    rw [label_first] at values
    exact (label_eq_first_iff R d v).mp values
  · intro member
    apply Subtype.ext
    change EulerianFourStar.label R d v = EulerianFourStar.label R d c
    rw [label_first]
    exact (label_eq_first_iff R d v).mpr member

include legal readback single observed in
theorem opposite_edge : G.Adj (label u) (label h) := by
  have atU := readback u legal.distinct.symm
  have atH := readback h (neighbour_away R d 0).symm
  apply (SourceConnectedFibres.outside_adjacency G q c single
    (by rw [atU]; exact legal.distinct.symm)
    (by rw [atH]; exact (neighbour_away R d 0).symm)).mp
  rw [atU,atH,observed]
  exact ⟨reverse R d 2,rfl,by simp only [reverse,R.alpha_involutive,spoke_source]⟩

include readback single observed in
theorem unique_parent (z : X)
    (inside : next z = p c) (edge : G.Adj (label u) z) : z = label h := by
  have atU := readback u legal.distinct.symm
  have atH := readback h (neighbour_away R d 0).symm
  have distinct : q (label u) ≠ q z := by
    intro same
    rcases single (label u) z same with same | atCore
    · exact edge.ne same
    · exact legal.distinct.symm (atU.symm.trans atCore)
  have native := SimpleGraph.map_adj_apply' (f := q) edge distinct
  rw [observed,atU] at native
  have member := (core_fibre R d legal (q z)).mp inside
  rcases member with atHub | atCore | atOpposite
  · rcases single z (label h) (atHub.trans atH.symm) with same | atCore
    · exact same
    · exact (neighbour_away R d 0).symm (atHub.symm.trans atCore) |>.elim
  · exact (legal.nonadjacent (atCore ▸ native.symm)).elim
  · exact (distinct (atU.trans atOpposite.symm)).elim

include readback single observed in
theorem leaf_birth : q (label u) ≠ c ∧ next (label u) = p c ∧
    ∃! z, next z = p c ∧ G.Adj (label u) z := by
  have atU := readback u legal.distinct.symm
  have atH := readback h (neighbour_away R d 0).symm
  refine ⟨by rw [atU]; exact legal.distinct.symm,?_,label h,⟨?_,?_⟩,?_⟩
  · change p (q (label u)) = p c
    rw [atU]
    exact (core_fibre R d legal u).mpr (Or.inr (Or.inr rfl))
  · change p (q (label h)) = p c
    rw [atH]
    exact (core_fibre R d legal h).mpr (Or.inl rfl)
  · exact opposite_edge R d legal G q label readback single observed
  · intro z member
    exact unique_parent R d legal G q label readback single observed z member.1 member.2

include readback single observed in
theorem not_leafless : ¬ (∀ x, next x = p c →
    ¬ ∃! z, next z = p c ∧ G.Adj x z) := by
  intro noLeaf
  obtain ⟨_,inside,leaf⟩ := leaf_birth R d legal G q label readback single observed
  exact noLeaf (label u) inside leaf

include readback single observed in
theorem actual_reduction (geometry : Geometry R) (four : degree R h = 4)
    (minimum : ∀ v, 3 ≤ degree R v) (fibres : SourceConnectedFibres.Connected G q) :
    let S := reduced R d geometry four minimum legal
    Geometry S ∧ Nat.card S.D + 12 = Nat.card R.D ∧
      G.map next = rotationPrimalGraph S ∧
      SourceConnectedFibres.SingleCore next (p c) ∧
      SourceConnectedFibres.Connected G next ∧
      (∀ C : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, v ≠ h → full v = C (p v)) ∧
      q (label u) ≠ c ∧ next (label u) = p c ∧
        ∃! z, next z = p c ∧ G.Adj (label u) z := by
  have atCore : p h = p c := (core_fibre R d legal h).mpr (Or.inl rfl)
  have singleFold : SourceConnectedFibres.SingleCore p (p c) := by
    rw [← atCore]
    exact NativeSourceFoldFibres.single_core R d legal
  have nextSingle := SourceConnectedFibres.single_comp q c single p (p c) singleFold rfl
  have nextFibres : SourceConnectedFibres.Connected G next := by
    apply SourceConnectedFibres.comp G q fibres p
    rw [observed]
    exact NativeSourceFoldFibres.connected_fibres R d legal
  have darts := reduced_dart_count R d geometry four minimum legal
  simp only [← Nat.card_eq_fintype_card] at darts
  exact ⟨sphere_reduced R d geometry four minimum legal,darts,
    NativeSourceFold.source_graph R d geometry four minimum legal G q observed,
    nextSingle,nextFibres,FourFoldFourColouring.reconstruct R d geometry four minimum legal,
    leaf_birth R d legal G q label readback single observed⟩

variable [G.LocallyFinite]

theorem retained_three_parent (geometry : Geometry R) (four : degree R h = 4)
    (minimum : ∀ v, 3 ≤ degree R v)
    (A : OriginalLowOddAncestry.Data G R c) (v : FoldVertex R d)
    (away : v ≠ p c) (three : degree (reduced R d geometry four minimum legal) v = 3)
    (atStar : (rotationPrimalGraph R).Adj h v.val)
    (atCore : (rotationPrimalGraph R).Adj c v.val) :
    G.degree (A.vertex v.val) = 5 := by
  have odd := (NativeCoreParity.four_parity R d geometry four minimum legal v away).mp
    (show Odd (degree (reduced R d geometry four minimum legal) v) by rw [three]; decide)
  have loss := NativeCoreFourSharedLoss.loss R d geometry four minimum legal v away atStar atCore
  rcases A.odd v.val (NativeCoreFourUpper.original_away R d legal v away) odd with five | low
  · exact five
  · omega

theorem exact_parent_six (A : OriginalOddAncestry.Data G R c)
    (four : degree R h = 4) (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6) :
    G.degree (A.vertex h) = 6 := by
  rcases degrees (A.vertex h) with five | six
  · have odd := (A.parity h (neighbour_away R d 0).symm).mpr five
    rw [four] at odd
    exact ((by decide : ¬ Odd 4) odd).elim
  · exact six

theorem preserving_pair_six (geometry : Geometry R) (four : degree R h = 4)
    (minimum : ∀ v, 3 ≤ degree R v) (A : OriginalOddAncestry.Data G R c)
    (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
    (sameBudget : (NativeCoreParity.oddOutside (reduced R d geometry four minimum legal)
      (p c)).card = (NativeCoreParity.oddOutside R c).card) :
    G.degree (A.vertex h) = 6 ∧ G.degree (A.vertex u) = 6 := by
  refine ⟨exact_parent_six R d G A four degrees,?_⟩
  have account := A.four_original_budget d geometry four minimum legal
  rw [sameBudget] at account
  rcases degrees (A.vertex u) with five | six
  · simp only [five,ite_true] at account
    omega
  · exact six

end
end FourColor.SourceFourFoldLeaf
