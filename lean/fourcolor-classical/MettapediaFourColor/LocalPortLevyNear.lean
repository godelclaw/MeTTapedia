import MettapediaFourColor.LocalPortLevyNotches

/-! # Reading the shorter interval between the two gaps -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W] [DecidableEq W]
include geo

theorem gaps_short (num : G.degree h = d) (gap : (spokesIn G sᶜ h).card = 2)
    (lo : 8 ≤ d) (hi : d ≤ 9) :
    ∃ r : Fin d → W, RimAt R h r ∧ ∃ i : Fin d, 0 < i.val ∧ i.val ≤ 4 ∧ r 0 ∉ s ∧ r i ∉ s ∧
      ∀ j, j ≠ 0 → j ≠ i → r j ∈ s := by
  obtain ⟨r,o,k,n,l,t,m⟩ := gaps_pair geo num gap
  have pos : 0 < k.val := Nat.pos_of_ne_zero (fun e => n (Fin.ext e))
  by_cases near : k.val ≤ 4
  · exact ⟨_,o,_,pos,near,l,t,m⟩
  have eq : (-k).val = d - k.val := by simp only [Fin.val_neg,n,ite_false]
  exact ⟨_,o.add k,-k,by omega,by omega,by simpa using t,by simpa using l,swap k m⟩

theorem near (sub : s ⊆ Fives G) (clean : Curvature.Seam.Clear R s)
    (avoid : ¬Ray.Row R s) (skip : ¬Broken R s) (num : G.degree h = d)
    (gap : (spokesIn G sᶜ h).card = 2) (lo : 8 ≤ d) (hi : d ≤ 9) :
    cost G s h ≤ 6 * (d-6) := by
  obtain ⟨r,o,k,n,u,l,t,m⟩ := gaps_short geo num gap lo hi
  have v3 : (3 : Fin d).val = 3 := Nat.mod_eq_of_lt (by omega : 3 < d)
  have v4 : (4 : Fin d).val = 4 := Nat.mod_eq_of_lt (by omega : 4 < d)
  by_cases small : k.val ≤ 2
  · exfalso
    refine avoid ⟨_,d,num,by omega,by omega,inferInstance,_,o.add 3,?_⟩
    intro i p
    have eq : (i+3).val = i.val + 3 := by
      rw [Fin.val_add,v3,Nat.mod_eq_of_lt p]
    exact m _ (fun e => by rw [e,Fin.val_zero] at eq; omega)
      (fun e => by rw [e] at eq; omega)
  rcases (show k.val = 4 ∨ k.val = 3 by omega) with f|f
  · have eq : k = 4 := Fin.ext (f.trans v4.symm)
    subst k
    exact (skip ⟨_,d,inferInstance,num,_,o,.inl ⟨by omega,m⟩⟩).elim
  have eq : k = 3 := Fin.ext (f.trans v3.symm)
  subst k
  rcases (show d = 8 ∨ d = 9 by omega) with rfl|rfl
  · exact eight_pair geo sub clean o num l t m
  exact nine_pair geo sub clean o num l t m

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
