import MettapediaFourColor.OddSingleSixTipDegree
import MettapediaFourColor.NativeCoreParity

/-!
# A uniform odd-vertex budget for actual odd fan children.

At most seven original odd exterior vertices survive. Every new odd
vertex is a free port, while the retained tip becomes degree two.
There are at most m plus two free ports, giving oddOutside at most
m plus nine. Core widths seven/nine/eleven therefore meet twelve.
-/
namespace FourColor.OddSingleSixOddBudget

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap ReferenceRotationRealization
open OddSingleSixNative (P Model data triangular)
open OddSingleSixNormalization (K q Form native labels core label_value)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (N : Form rotation d cyclic arity tri five six sphere low)

local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

theorem old_or_free (outer : N.Dart) (v : Orbit N.map.node)
    (away : v ≠ core rotation d cyclic arity tri five six sphere low degrees N)
    (odd : Odd (degree (native rotation d cyclic arity tri five six sphere low N outer) v)) :
    ∃ w : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2),
      w ∉ K rotation d cyclic arity tri five six sphere low ∧
      labels rotation d cyclic arity tri five six sphere low degrees N v =
        q rotation d cyclic arity tri five six sphere low w ∧
      ((Model rotation d cyclic arity tri five six sphere low).degree w = 5 ∨
        ∃ i : Fin (m + 2), w = .inl
          (P rotation d cyclic arity tri five six sphere low (free (m := m + 2) i))) := by
  obtain ⟨w,outside,value⟩ :=
    OddSingleSixDegreeBounds.outside_label rotation d cyclic arity tri
      five six sphere low degrees N v away
  rcases OddSingleSixPentagons.old_profile rotation d cyclic arity tri five six sphere low
      degrees w outside with atFive | atSix
  · exact ⟨w,outside,value,Or.inl atFive⟩
  · by_cases isFree : ∃ i : Fin (m + 2),
        w = .inl (P rotation d cyclic arity tri five six sphere low (free (m := m + 2) i))
    · exact ⟨w,outside,value,Or.inr isFree⟩
    · have notTip :
          w ≠ .inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2))) := by
        intro same
        obtain ⟨point,atVertex⟩ := Quotient.exists_rep v
        have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
          outer point).symm.trans ((congrArg (labels rotation d cyclic arity tri five six sphere low
            degrees N) atVertex).trans value)
        rw [same] at observed
        have exactDegree := OddSingleSixTipDegree.two rotation d cyclic arity tri
          five six sphere low
          degrees N outer point observed
        change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ = 2
          at exactDegree
        rw [atVertex] at exactDegree
        rw [exactDegree] at odd
        exact (by decide : ¬ Odd 2) odd
      have notFree : ∀ i : Fin (m + 2),
          w ≠ .inl (P rotation d cyclic arity tri five six sphere low (free (m := m + 2) i)) :=
        fun i same => isFree ⟨i,same⟩
      have no_digons := ClosedFanAllHatDigons.no_digons (m := m + 2)
        (P rotation d cyclic arity tri five six sphere low)
        (OddSingleSixPorts.injective rotation d cyclic arity tri five six sphere low degrees)
        (OddSingleSixRecognition.independent rotation d cyclic arity tri
          five six sphere low degrees)
        (data rotation d cyclic arity tri five six sphere low)
        (triangular rotation d cyclic arity tri five six sphere low) w outside notTip notFree
      obtain ⟨point,rfl⟩ := Quotient.exists_rep v
      have observed := (label_value rotation d cyclic arity tri five six sphere low degrees N
        outer point).symm.trans value
      have account := OddSingleSixDegreeBounds.balance rotation d cyclic arity tri
        five six sphere low degrees N outer point w outside observed
      rw [no_digons,Finset.card_empty,Nat.add_zero,atSix] at account
      change degree (native rotation d cyclic arity tri five six sphere low N outer) ⟦point⟧ = 6
        at account
      rw [account] at odd
      exact (by decide : ¬ Odd 6) odd |>.elim

variable (positive : 1 ≤ m)

include positive in
theorem budget (outer : N.Dart) :
    (NativeCoreParity.oddOutside (native rotation d cyclic arity tri five six sphere low N outer)
      (core rotation d cyclic arity tri five six sphere low degrees N)).card ≤ m + 9 := by
  let O := NativeCoreParity.oddOutside
    (native rotation d cyclic arity tri five six sphere low N outer)
    (core rotation d cyclic arity tri five six sphere low degrees N)
  let L := labels rotation d cyclic arity tri five six sphere low degrees N
  let old := (OddSingleSixPentagons.remaining rotation d cyclic arity tri five six sphere low).image
    (q rotation d cyclic arity tri five six sphere low)
  let free := Finset.univ.image (fun i : Fin (m + 2) =>
    q rotation d cyclic arity tri five six sphere low
    (.inl (P rotation d cyclic arity tri five six sphere low (free (m := m + 2) i))))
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
    (OddSingleSixPentagons.remaining_bound rotation d cyclic arity tri
      five six sphere low degrees positive)
  have new : free.card ≤ m + 2 := by
    exact Finset.card_image_le.trans_eq (by simp only [Finset.card_univ,Fintype.card_fin])
  change O.card ≤ m + 9
  omega

end
end FourColor.OddSingleSixOddBudget
