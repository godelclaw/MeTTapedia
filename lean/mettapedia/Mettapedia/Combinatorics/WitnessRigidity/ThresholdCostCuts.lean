import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostSum

/-!
# One further negation for every threshold of a sum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable (A : Scale X) (B : Scale Y) {k r t u : ℕ}

variable (ht : 0 < t) (ht' : t ≤ A.cap + B.cap)

theorem left (y : Y) (hp : 0 < t - B.value y) (hu : t - B.value y ≤ A.cap) :
    Window (cut (combine A B) ht ht') (cut A hp hu) (fun x => (x,y)) :=
  ⟨section₁ A B y,(axis₁ A B y).inputs,(axis₁ A B y).bound.trans A.size⟩

theorem right (x : X) (hp : 0 < t - A.value x) (hu : t - A.value x ≤ B.cap) :
    Window (cut (combine A B) ht ht') (cut B hp hu) (fun y => (x,y)) :=
  ⟨section₂ A B x,(axis₂ A B x).inputs,(axis₂ A B x).bound.trans B.size⟩

theorem keep_left (ha : Robust A k r) : Hard (cut (combine A B) ht ht') k r := by
  obtain ⟨y,hp,hu⟩ := balance B A ht (by omega)
  exact (left A B ht ht' y hp hu).raise (ha _ hp hu)

theorem keep_right (hb : Robust B k r) : Hard (cut (combine A B) ht ht') k r := by
  obtain ⟨x,hp,hu⟩ := balance A B ht ht'
  exact (right A B ht ht' x hp hu).raise (hb _ hp hu)

theorem from_left (ha : Robust A k r) (hb : Robust B k r) (hl : t ≤ A.cap) :
    Hard (cut (combine A B) ht ht') (k+1) r := by
  have he := B.zero
  have h := left A B ht ht' B.lo (by omega) (by omega)
  apply rise_at (Z := Y) h (ha _ _ _)
  intro x hx
  change atLeast A.value (t - B.value B.lo) x = false at hx
  simp only [atLeast,decide_eq_false_iff_not] at hx
  obtain ⟨v,hv,hv'⟩ := A.higher x (t-1) (by omega) (by omega)
  have := B.pos
  have hw := right A B ht ht' v (by omega) (by omega)
  exact ⟨_,_,hw,fun y => sees A B hv (B.bottom y),hb _ _ _⟩

theorem from_right (ha : Robust A k r) (hb : Robust B k r) (hl : t ≤ B.cap) :
    Hard (cut (combine A B) ht ht') (k+1) r := by
  have he := A.zero
  have h := right A B ht ht' A.lo (by omega) (by omega)
  apply rise_at (Z := X) h (hb _ _ _)
  intro y hy
  change atLeast B.value (t - A.value A.lo) y = false at hy
  simp only [atLeast,decide_eq_false_iff_not] at hy
  obtain ⟨v,hv,hv'⟩ := B.higher y (t-1) (by omega) (by omega)
  have := A.pos
  have hw := left A B ht ht' v (by omega) (by omega)
  exact ⟨_,_,hw,fun x => sees A B (A.bottom x) hv,ha _ _ _⟩

theorem from_top (ha : Robust A k r) (hb : Robust B k r) (hl : A.cap < t) (hr : B.cap < t) :
    Hard (cut (combine A B) ht ht') (k+1) r := by
  have he := B.full
  have h := left A B ht ht' B.hi (by omega) (by omega)
  apply fall_at (Z := Y) h (ha _ _ _)
  intro x hx
  change atLeast A.value (t - B.value B.hi) x = true at hx
  rw [atLeast,decide_eq_true_eq] at hx
  have := A.bound x
  have hw := right A B ht ht' x (by omega) (by omega)
  exact ⟨_,_,hw,fun y => sees A B (self_seen _ x) (B.top y),hb _ _ _⟩

theorem robust_sum (ha : Robust A k r) (hb : Robust B k r) : Robust (combine A B) (k+1) r := by
  intro t ht ht'
  by_cases hl : t ≤ A.cap
  · exact from_left A B ht ht' ha hb hl
  by_cases hr : t ≤ B.cap
  · exact from_right A B ht ht' ha hb hr
  exact from_top A B ht ht' ha hb (by omega) (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
