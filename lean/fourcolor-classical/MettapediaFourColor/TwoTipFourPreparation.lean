import MettapediaFourColor.TwoTipFourModel
import MettapediaFourColor.TwoTipPairedFanRepair

/-!
# Actual two-tip stars supply the shared exterior preparation

The two retained tips are distinct and lie outside every rigid attachment.
If they are adjacent, their colours already differ. Otherwise the complete
six-valent star at the second tip has only two rigid neighbours and one
additional exterior neighbour. This supplies the geometric hypothesis of
the single shared Kempe exchange, without attachment independence or a
colouring assumption in the geometric supplier.
-/
namespace FourColor.TwoTipFourPreparation

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation TwoTipPairedFanRepair
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (k : ℕ) (bound : k ≤ 4)
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 10)
  (tri : Triangular rotation)
  (lower : ∀ i : Fin 10, 5 ≤ G.degree (PuncturedStarReturns.rim rotation d i))
  (chordless : ∀ i j : Fin 10,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)

local notation "R" => PuncturedStarReturns.rim rotation d (n := 5)
local notation "B" => MixedRimStars.boundary rotation d cyclic arity tri
local notation "j" => TwoTipFourIndices.tip k bound
local notation "H" => TwoTipFourPorts.graph (G := G) rotation d k bound
local notation "a" => TwoTipFourPorts.first rotation d k bound cyclic arity
local notation "b" => TwoTipFourPorts.second rotation d k bound cyclic arity
local notation "ha" => TwoTipFourPorts.hatA rotation d k bound cyclic arity tri lower chordless
local notation "fa" => TwoTipFourPorts.freeA rotation d k bound cyclic arity tri lower chordless
local notation "hb" => TwoTipFourPorts.hatB rotation d k bound cyclic arity tri lower chordless
local notation "fb" => TwoTipFourPorts.freeB rotation d k bound cyclic arity tri lower chordless

include cyclic arity in
theorem tips_distinct : b ≠ a := by
  intro same
  have values := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity
    (congrArg Subtype.val same)
  have index := congrArg Fin.val values
  change 2 * k + 1 = 0 at index
  omega

theorem hatA_not_rim (i : Fin (k + 1)) (l : Fin 10) : (ha i).val ≠ R l := by
  simp only [TwoTipFourPorts.hatA]
  split_ifs
  all_goals exact MixedRimStars.boundary_ne_rim rotation d cyclic arity tri lower chordless _ l

theorem hatB_not_rim (i : Fin (4 - k + 1)) (l : Fin 10) : (hb i).val ≠ R l := by
  simp only [TwoTipFourPorts.hatB]
  split_ifs
  all_goals exact MixedRimStars.boundary_ne_rim rotation d cyclic arity tri lower chordless _ l

theorem tips_outside : b ∉ rigid ha hb ∧ a ∉ rigid ha hb := by
  constructor
  all_goals
    rintro (⟨i,same⟩ | ⟨i,same⟩)
    · exact hatA_not_rim rotation d k bound cyclic arity tri lower chordless i _
        (congrArg Subtype.val same)
    · exact hatB_not_rim rotation d k bound cyclic arity tri lower chordless i _
        (congrArg Subtype.val same)

variable (six : G.degree (PuncturedStarReturns.rim rotation d
  (TwoTipFourIndices.tip k bound)) = 6)

include six chordless in
theorem extra_kept : MixedRimStars.extra rotation d cyclic arity tri j ∈
    TwoTipFourPorts.keep rotation d k bound :=
  ⟨MixedRimStars.extra_ne_hub rotation d cyclic arity tri j six,
    fun p => MixedRimStars.extra_ne_rim rotation d cyclic arity tri chordless
      j (TwoTipFourIndices.slot k bound p) six⟩

def extra : TwoTipFourPorts.Exterior rotation d k bound :=
  ⟨MixedRimStars.extra rotation d cyclic arity tri j,
    extra_kept rotation d k bound cyclic arity tri chordless six⟩

include six in
theorem geometry : (H).Adj b a ∨ ∀ w, (H).Adj b w →
    w ∈ rigid ha hb ∨ w = extra rotation d k bound cyclic arity tri chordless six := by
  by_cases empty : k = 0
  · left
    change G.Adj (R j) (R 0)
    have same : j = (0 : Fin 10) + 1 := Fin.ext (by simp [TwoTipFourIndices.tip,empty])
    rw [same]
    exact (Corner.rotate rotation tri
      (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity (0 : Fin 10))).1.symm
  by_cases full : k = 4
  · left
    change G.Adj (R j) (R 0)
    have same : j + 1 = (0 : Fin 10) := Fin.ext (by simp [TwoTipFourIndices.tip,full])
    have corner := (Corner.rotate rotation tri
      (EvenWheelBoundaryReading.hub_corner rotation d cyclic arity j)).1
    simpa only [same] using corner
  right
  intro w edge
  rcases MixedRimStars.six_neighbours rotation d cyclic arity tri j six w.val edge with
    next | hub | previous | left | middle | right
  · have active : TwoTipFourIndices.slot k bound
        (.inr (⟨0,by omega⟩,false)) = j + 1 := by
      apply Fin.ext
      simp only [TwoTipFourIndices.slot,Sum.elim_inr,TwoTipFourIndices.second,
        TwoTipFourIndices.offset,Fin.val_mk,Bool.false_eq_true,ite_false,Fin.val_add,
        Fin.val_one,TwoTipFourIndices.tip]
      rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 + 1 < 10)]
    exact (w.property.2 (.inr (⟨0,by omega⟩,false)) (next.trans (congrArg R active.symm))).elim
  · exact (w.property.1 hub).elim
  · have active : TwoTipFourIndices.slot k bound
        (.inl (⟨k - 1,by omega⟩,true)) = j - 1 := by
      apply Fin.ext
      simp only [TwoTipFourIndices.slot,Sum.elim_inl,TwoTipFourIndices.first,
        TwoTipFourIndices.offset,Fin.val_mk,ite_true,Fin.val_sub,Fin.val_one,
        TwoTipFourIndices.tip]
      omega
    exact (w.property.2 (.inl (⟨k - 1,by omega⟩,true))
      (previous.trans (congrArg R active.symm))).elim
  · left
    apply Or.inl
    refine ⟨⟨k,by omega⟩,Subtype.ext ?_⟩
    rw [TwoTipFourPorts.hatA_value rotation d k bound cyclic arity tri lower chordless
      (by omega : 0 < k)]
    rw [left]
    apply congrArg B
    apply Fin.ext
    simp only [Fin.val_sub,TwoTipFourIndices.tip,Fin.val_one]
    omega
  · exact Or.inr (Subtype.ext middle)
  · left
    apply Or.inr
    refine ⟨⟨0,by omega⟩,Subtype.ext ?_⟩
    rw [TwoTipFourPorts.hatB_value rotation d k bound cyclic arity tri lower chordless
      (by omega : k < 4)]
    rw [right]
    rfl

end
end FourColor.TwoTipFourPreparation
