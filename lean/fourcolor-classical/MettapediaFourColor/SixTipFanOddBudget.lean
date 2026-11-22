import MettapediaFourColor.SixTipFanTipDegree
import MettapediaFourColor.NativeCoreParity

/-!
# The normalized eleven-fan stays within the twelve-odd induction domain

At most seven original pentagons survive outside the contracted cluster.
Every new odd vertex is one of the five free ports: all other exterior
degrees are unchanged, and the retained tip has normalized degree two.
Injective complete vertex labels therefore give the required bound twelve.
No exact free-port degree formula or favourable colouring is needed.
-/
namespace FourColor.SixTipFanOddBudget

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap ReferenceRotationRealization
open SixTipFanNative (P Model data triangular)
open SixTipFanNormalization (K q Form native labels core label_value)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (N : Form rotation d cyclic arity tri five six sphere low)

local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

theorem old_or_free (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere low degrees N)
    (odd : Odd (degree (native rotation d cyclic arity tri five six sphere low N outer) v)) :
    ∃ w : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5,
      w ∉ K rotation d cyclic arity tri five six sphere low ∧
      labels rotation d cyclic arity tri five six sphere low degrees N v =
        q rotation d cyclic arity tri five six sphere low w ∧
      ((Model rotation d cyclic arity tri five six sphere low).degree w = 5 ∨
        ∃ i : Fin 5, w = .inl
          (P rotation d cyclic arity tri five six sphere low (free (m := 5) i))) := by
  obtain ⟨w,outside,value⟩ :=
    SixTipFanDegreeBounds.outside_label rotation d cyclic arity tri
      five six sphere low degrees N v away
  rcases SixTipFanPentagons.old_profile rotation d cyclic arity tri five six sphere low
      degrees w outside with atFive | atSix
  · exact ⟨w,outside,value,Or.inl atFive⟩
  · by_cases isFree : ∃ i : Fin 5,
        w = .inl (P rotation d cyclic arity tri five six sphere low (free (m := 5) i))
    · exact ⟨w,outside,value,Or.inr isFree⟩
    · have notTip :
          w ≠ .inl (P rotation d cyclic arity tri five six sphere low (tip (m := 5))) := by
        intro same
        obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
        have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
          outer point).symm.trans ((congrArg (labels rotation d cyclic arity tri five six sphere low
            degrees N) atVertex).trans value)
        rw [same] at observed
        have exactDegree := SixTipFanTipDegree.two rotation d cyclic arity tri five six sphere low
          degrees N outer point observed
        change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ = 2
          at exactDegree
        rw [atVertex] at exactDegree
        rw [exactDegree] at odd
        exact (by decide : ¬ Odd 2) odd
      have notFree : ∀ i : Fin 5,
          w ≠ .inl (P rotation d cyclic arity tri five six sphere low (free (m := 5) i)) :=
        fun i same => isFree ⟨i,same⟩
      have no_digons := ClosedFanAllHatDigons.no_digons (m := 5)
        (P rotation d cyclic arity tri five six sphere low)
        (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees)
        (SixTipFanRecognition.independent rotation d cyclic arity tri five six sphere low degrees)
        (data rotation d cyclic arity tri five six sphere low)
        (triangular rotation d cyclic arity tri five six sphere low) w outside notTip notFree
      obtain ⟨point,rfl⟩ := Quotient.exists_rep v
      have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
        outer point).symm.trans value
      have account := SixTipFanDegreeBounds.balance rotation d cyclic arity tri
        five six sphere low degrees N outer point w outside observed
      rw [no_digons,Finset.card_empty,Nat.add_zero,atSix] at account
      change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ = 6
        at account
      rw [account] at odd
      exact (by decide : ¬ Odd 6) odd |>.elim

theorem budget (outer : N.Dart) :
    (NativeCoreParity.oddOutside (native rotation d cyclic arity tri five six sphere low N outer)
      (core rotation d cyclic arity tri five six sphere low degrees N)).card ≤ 12 := by
  let O := NativeCoreParity.oddOutside
    (native rotation d cyclic arity tri five six sphere low N outer)
    (core rotation d cyclic arity tri five six sphere low degrees N)
  let L := labels rotation d cyclic arity tri five six sphere low degrees N
  let old := (SixTipFanPentagons.remaining rotation d cyclic arity tri five six sphere low).image
    (q rotation d cyclic arity tri five six sphere low)
  let free := Finset.univ.image (fun i : Fin 5 => q rotation d cyclic arity tri five six sphere low
    (.inl (P rotation d cyclic arity tri five six sphere low (free (m := 5) i))))
  have covered : O.image L ⊆ old ∪ free := by
    intro label member
    obtain ⟨v,oddMember,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp oddMember).2
    obtain ⟨w,outside,value,atFive | ⟨i,atFree⟩⟩ := old_or_free rotation d cyclic arity tri
      five six sphere low degrees N outer v away odd
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨w,?_,value.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,atFive⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [← atFree]; exact value.symm⟩
  have count := (Finset.card_le_card covered).trans (Finset.card_union_le old free)
  rw [Finset.card_image_of_injective _ L.injective] at count
  have original : old.card ≤ 7 := Finset.card_image_le.trans
    (SixTipFanPentagons.remaining_bound rotation d cyclic arity tri five six sphere low degrees)
  have new : free.card ≤ 5 := by
    exact Finset.card_image_le.trans_eq (by simp only [Finset.card_univ,Fintype.card_fin])
  change O.card ≤ 12
  omega

end
end FourColor.SixTipFanOddBudget
