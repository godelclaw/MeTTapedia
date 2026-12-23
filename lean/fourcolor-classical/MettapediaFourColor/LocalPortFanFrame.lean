import MettapediaFourColor.LocalPortDeploy
import MettapediaFourColor.LocalPortThread
import MettapediaFourColor.LocalPortRegionPair

/-!
# The two contacts of a thin petal

Read the petals in positive rotation order. Y i lies between petals
i-1 and i. Two adjacent seam vertices must be consecutive, and a
degree-five petal has precisely its two seams outside the wheel.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n : ℕ}
namespace Fan
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index n → V}

structure Frame (G : SimpleGraph V) (x : V) (P Y : Index n → V) : Prop where
  petals : Function.Injective P
  seams : Function.Injective Y
  spoke : ∀ i, G.Adj x (P i)
  next : ∀ i, G.Adj (P i) (P (i+1))
  outer : ∀ i, Y i ∉ core G x
  link : ∀ i j, G.Adj (P i) (Y j) ↔ i+1 = j ∨ i = j
  consecutive : ∀ i j, G.Adj (Y i) (Y j) → i+1 = j ∨ j+1 = i

def Thin (G : SimpleGraph V) (x : V) (P Y : Index n → V) (i : Index n) :=
  ∀ v, v ∉ core G x → G.Adj (P i) v → v = Y i ∨ v = Y (i+1)

section Reading
variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (deg : G.degree d.fst = n + 5)

abbrev before (i : Index n) := GeometricWheelIndependentHats.seam R geo d deg (i-1)

theorem read : Frame G d.fst (petal R d) (before geo d deg) := by
  have link (i j : Index n) : G.Adj (petal R d i) (before geo d deg j) ↔ i+1 = j ∨ i = j := by
    rw [before,GeometricWheelIndependentHats.petal_seam_iff,sub_add_cancel,eq_sub_iff_add_eq]
  refine ⟨petal_injective R d geo.cyclic deg,?_,petal_adjacent R d,
    fun i => (EvenWheelBoundaryReading.base R d geo.cyclic deg geo.triangular i).adj,?_,link,?_⟩
  · intro i j eq
    have congr : i - 1 = j - 1 := WheelHatReading.hat_injective R d geo.cyclic deg geo.triangular
      (fun _ => geo.minimum_degree _) geo.triangle_facial geo.four_cycle_chord eq
    simpa only [sub_add_cancel] using congrArg (· + (1 : Index n)) congr
  · intro i
    exact not_or.mpr ⟨WheelHatReading.hat_ne_hub R d geo.cyclic deg geo.triangular
        (fun _ => geo.minimum_degree _) (i-1),
      WheelHatReading.hub_not_adj_hat R d geo.cyclic deg geo.triangular
        (fun _ => geo.minimum_degree _) geo.triangle_facial (i-1)⟩
  intro i j e
  have ne : i ≠ j := fun h => e.ne (congrArg _ h)
  obtain ⟨k,_,ki,kj⟩ := GeometricWheelIndependentHats.adjacent_seams R geo d deg (i-1) (j-1) e
  rcases (link k i).mp ki with a|a <;> rcases (link k j).mp kj with b|b
  · exact False.elim (ne (a.symm.trans b))
  · exact .inr (b ▸ a)
  · exact .inl (a ▸ b)
  exact False.elim (ne (a.symm.trans b))

theorem thin (i : Index n) (five : G.degree (petal R d i) = 5) :
    Thin G d.fst (petal R d) (before geo d deg) i := by
  intro v off edge
  let b := EvenWheelBoundaryReading.base R d geo.cyclic deg geo.triangular i
  obtain ⟨j,h⟩ := WheelNeighborhood.covers R b geo.cyclic five edge
  change (WheelNeighborhood.around R b j.val).snd = v at h
  have lo : 3 ≤ j.val := by
    by_contra! small
    have mem := Layout.begin_core geo d deg (-i) j.val small
    rw [Layout.point,neg_neg] at mem
    exact off (h ▸ show (WheelNeighborhood.around R b j.val).snd ∈ core G d.fst from mem)
  rcases (show j.val = 3 ∨ j.val = 4 by omega) with first|last
  · left
    rw [← h,first]
    simp only [before,GeometricWheelIndependentHats.seam,WheelHatReading.hat,
      WheelHatReading.port,boundary,sub_add_cancel]
    rfl
  right
  have seam := last_seam R d geo.cyclic deg geo.triangular i
  rw [five] at seam
  rw [← h,last,before,add_sub_cancel_right]
  exact seam

end Reading
end Fan
end
end FourColor.Augment.Local.Port.Wheel
