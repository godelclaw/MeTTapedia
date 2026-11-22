import MettapediaFourColor.SingleSixAdjacentFanTips
import MettapediaFourColor.FiveRimEvenBudget
import MettapediaFourColor.NativeCoreParity

/-!
# A uniform odd-vertex budget for the adjacent-tip fan child

Euler supplies twice m plus twelve original odd vertices. The operation
removes twice m plus four distinct odd petals, leaving at most eight
original odd vertices outside the cluster. New odd vertices can occur
only at the m plus two free attachments. The retained six-valent tip
becomes degree four and does not create a new odd vertex.
-/
namespace FourColor.SingleSixAdjacentFanOddBudget

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap ReferenceRotationRealization
open SingleSixAdjacentFanNormalization (operation K q Form native)
open SingleSixAdjacentFanFrame (labels core label_value)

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
local notation "Q" => q rotation d cyclic arity tri five six sphere minimum degrees

def remaining : Finset V := Finset.univ.filter (fun v => v ∉ cluster ∧ G.degree v = 5)

theorem remaining_bound :
    (remaining rotation d cyclic arity tri five six sphere minimum degrees).card ≤ 8 := by
  let old := remaining rotation d cyclic arity tri five six sphere minimum degrees
  let removed : Finset V := Finset.univ.image (O).petal
  have count : removed.card = 2 * m + 4 := by
    rw [Finset.card_image_of_injective _ (O).petal_injective]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    change (m + 2) * 2 = 2 * m + 4
    omega
  have apart : Disjoint old removed := by
    apply Finset.disjoint_left.mpr
    intro v member inside
    have outside := (Finset.mem_filter.mp member).2.1
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp inside
    exact outside ((O).petal_inside p)
  have covered : old ∪ removed ⊆ MatchedWheelOddBudget.originalOdd (G := G) := by
    intro v member
    have atFive : G.degree v = 5 := by
      rcases Finset.mem_union.mp member with outside | inside
      · exact (Finset.mem_filter.mp outside).2.2
      · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp inside
        exact SingleSixEvenWheelGeometry.petals_five rotation d five p
    simp only [MatchedWheelOddBudget.originalOdd,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [atFive]
    decide
  have bound := Finset.card_le_card covered
  rw [Finset.card_union_of_disjoint apart,count,
    FiveRimEvenBudget.source_odd rotation d sphere arity degrees] at bound
  change old.card ≤ 8
  omega

variable (N : Form rotation d cyclic arity tri five six sphere minimum degrees)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "L" => labels rotation d cyclic arity tri five six sphere minimum degrees N
local notation "c" => core rotation d cyclic arity tri five six sphere minimum degrees N

theorem old_or_free (outer : N.Dart) (v : Orbit N.map.node) (away : v ≠ c)
    (odd : Odd (degree (native rotation d cyclic arity tri five six sphere minimum degrees
      N outer) v)) : ∃ w : V, w ∉ cluster ∧ (L) v = Q w ∧
      (G.degree w = 5 ∨ ∃ i : Fin (m + 2), w = (O).free i) := by
  obtain ⟨w,outside,value⟩ := SingleSixAdjacentFanFrame.outside_label rotation d cyclic arity tri
    five six sphere minimum degrees N v away
  have notHub : w ≠ d.fst := by intro same; subst w; exact outside (O).hub_inside
  rcases degrees w notHub with atFive | atSix
  · exact ⟨w,outside,value,Or.inl atFive⟩
  · by_cases isFree : ∃ i : Fin (m + 2), w = (O).free i
    · exact ⟨w,outside,value,Or.inr isFree⟩
    · have notStart : w ≠ (O).start := by
        intro same
        have original := five 1 (by
          intro equal
          have eqVal := congrArg Fin.val equal
          simp only [Fin.val_one,Fin.val_zero] at eqVal
          omega)
        change G.degree (O).start = 5 at original
        rw [same,original] at atSix
        omega
      have notFinish : w ≠ (O).finish := by
        intro same
        obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
        have observed := (label_value rotation d cyclic arity tri five six sphere minimum degrees
          N outer point).symm.trans ((congrArg (L) atVertex).trans value)
        rw [same] at observed
        have exactDegree := SingleSixAdjacentFanTips.four rotation d cyclic arity tri
          five six sphere minimum degrees N outer point observed
        change degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
          ⟦point⟧ = 4 at exactDegree
        rw [atVertex] at exactDegree
        rw [exactDegree] at odd
        exact (by decide : ¬ Odd 4) odd
      have notFree : ∀ i, w ≠ (O).free i := fun i same => isFree ⟨i,same⟩
      have noDigons := AdjacentTipFanDigons.no_digons (O) rotation tri w outside
        notStart notFinish notFree
      obtain ⟨point,rfl⟩ := Quotient.exists_rep v
      have observed := (label_value rotation d cyclic arity tri five six sphere minimum degrees
        N outer point).symm.trans value
      have account := SingleSixAdjacentFanFrame.balance rotation d cyclic arity tri
        five six sphere minimum degrees N outer point w outside observed
      rw [noDigons,Finset.card_empty,Nat.add_zero,atSix] at account
      change degree (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
        ⟦point⟧ = 6 at account
      rw [account] at odd
      exact (by decide : ¬ Odd 6) odd |>.elim

theorem budget (outer : N.Dart) :
    (NativeCoreParity.oddOutside (native rotation d cyclic arity tri five six sphere minimum
      degrees N outer) c).card ≤ m + 10 := by
  let odd := NativeCoreParity.oddOutside
    (native rotation d cyclic arity tri five six sphere minimum degrees N outer) c
  let old := (remaining rotation d cyclic arity tri five six sphere minimum degrees).image Q
  let free := Finset.univ.image (fun i : Fin (m + 2) => Q ((O).free i))
  have covered : odd.image (L) ⊆ old ∪ free := by
    intro label member
    obtain ⟨v,oddMember,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨away,atOdd⟩ := (Finset.mem_filter.mp oddMember).2
    obtain ⟨w,outside,value,atFive | ⟨i,atFree⟩⟩ := old_or_free rotation d cyclic arity tri
      five six sphere minimum degrees N outer v away atOdd
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨w,?_,value.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,atFive⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [← atFree]; exact value.symm⟩
  have count := (Finset.card_le_card covered).trans (Finset.card_union_le old free)
  rw [Finset.card_image_of_injective _ (L).injective] at count
  have original : old.card ≤ 8 := Finset.card_image_le.trans
    (remaining_bound rotation d cyclic arity tri five six sphere minimum degrees)
  have new : free.card ≤ m + 2 :=
    Finset.card_image_le.trans_eq (by simp only [Finset.card_univ,Fintype.card_fin])
  change odd.card ≤ m + 10
  omega

end
end FourColor.SingleSixAdjacentFanOddBudget
