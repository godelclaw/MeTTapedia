import MettapediaFourColor.LocalPortFloodOppositeSide

/-!
# Find the beginning of a run of long petals
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

theorem begin_long_run {n : ℕ} (a : Index n → ℕ) (five : a 0 = 5)
    (low : ∀ i, a i = 5 ∨ a i = 6)
    (pair : ∃ i, a i = 6 ∧ a (i + 1) = 6) :
    ∃ b, a b = 5 ∧ a (b + -1) = 6 ∧ a (b + -2) = 6 := by
  obtain ⟨i,u,v⟩ := pair
  by_contra absent
  have two : (2 : Index n) = 1 + 1 := by norm_num
  have next (j) (l : a j = 6) (r : a (j + 1) = 6) : a (j + 1 + 1) = 6 := by
    refine (low _).resolve_left fun e => absent ⟨_,e,?_,?_⟩
    · rwa [add_neg_cancel_right]
    rwa [add_assoc j 1 1,← two,add_neg_cancel_right]
  have step (k : ℕ) : a (i + k) = 6 ∧ a (i + k + 1) = 6 := by
    induction k with
    | zero => simpa only [Nat.cast_zero,add_zero] using And.intro u v
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨ih.2,next _ ih.1 ih.2⟩
  have h := (step (-i).val).1
  rw [Fin.cast_val_eq_self,add_neg_cancel,five] at h
  contradiction

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R)

include geo in
theorem run_dart {n : ℕ} {x p s y : W} (size : H.degree x = n + 5)
    (five : H.degree p = 5) (pet : H.Adj x p)
    (low : ∀ w, H.Adj x w → H.degree w = 5 ∨ H.degree w = 6)
    (a : H.Adj x s) (b : H.Adj x y) (c : H.Adj s y)
    (l : H.degree s = 6) (r : H.degree y = 6) :
    ∃ d : H.Dart, d.fst = x ∧ H.degree (petal R d (0 : Index n)) = 5 ∧
      H.degree (petal R d (-(1 : Index n))) = 6 ∧ H.degree (petal R d (-(2 : Index n))) = 6 := by
  let d : H.Dart := ⟨(x,p),pet⟩
  let z (i : Index n) := petal R d i
  obtain ⟨i,rfl⟩ : ∃ i, z i = s := WheelNeighborhood.covers R d geo.cyclic size a
  obtain ⟨j,rfl⟩ : ∃ j, z j = y := WheelNeighborhood.covers R d geo.cyclic size b
  have pos := (petal_edge_iff R d geo.cyclic size geo.triangular geo.triangle_facial i j).mp c
  have cons : ∃ t, H.degree (z t) = 6 ∧ H.degree (z (t + 1)) = 6 := by
    rcases pos with rfl|rfl
    · exact ⟨_,l,r⟩
    exact ⟨_,r,l⟩
  obtain ⟨u,h,s,t⟩ := begin_long_run (fun i => H.degree (z i)) five
    (fun i => low _ (petal_adjacent R d i)) cons
  let e := WheelNeighborhood.around R d u.val
  have move (i : Index n) : petal R e (-i) = z (u + -i) := by
    have eq := Wheel.shift R geo.cyclic d size (-u) i
    rw [neg_neg,neg_add,neg_neg,add_comm (-i)] at eq
    exact eq
  refine ⟨e,WheelNeighborhood.around_fst R d _,h,?_,?_⟩
  · rwa [move]
  rwa [move]

end Flood

end
end FourColor.Augment.Local.Port.Height
