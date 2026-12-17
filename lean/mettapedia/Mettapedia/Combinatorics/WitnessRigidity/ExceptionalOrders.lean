import Mettapedia.Combinatorics.WitnessRigidity.CenteredSpace

/-!
# Higher orders and exceptional cancellations

Handle the top filtration level by the generalized Hamming bound.
At a split with a cancellation across the bit, the plane estimates
supply the cost that dimension counting alone would miss.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

def Bound (f : Finset ι → F) (Y : Finset ι) (V : Submodule F (Finset ι → F)) :=
  (cost V Y.card + 4) * 2^Y.card ≤ 4 * weight f

theorem sufficient (h : cost V Y.card + 4 ≤ m) (t : m * 2^Y.card ≤ 4 * weight f) :
    Bound f Y V := (Nat.mul_le_mul_right _ h).trans t

theorem higher (hs : Family f Y V) (p : Pivot f Y) (dim : finrank F V ≤ 3)
    (top : 0 < finrank F (level V (Y.card+2))) : Bound f Y V := by
  have cap := cost_bound dim Y.card
  have high := Submodule.finrank_mono (level_le V (Y.card+2))
  have cov : Carries (univ.filter fun x => f x ≠ 0) (level V (Y.card+2)) :=
    fun u hu => hs.carries u hu.1
  have est : Estimate (finrank F (level V (Y.card+2))) (Y.card+2) (weight f) :=
    cov.generalized inf_le_right
  unfold Estimate at est
  rw [pow_add] at est
  by_cases a : finrank F (level V (Y.card+2)) = 3
  · rw [a] at est
    exact sufficient (m := 28) (by omega) (by norm_num at est; omega)
  by_cases b : finrank F (level V (Y.card+2)) = 2
  · rw [b] at est
    exact sufficient (m := 24) (by omega) (by norm_num at est; omega)
  obtain ⟨g,d,_⟩ := hs.exists_direction top
  have z : pairing f Y g g = 0 := by
    have v : Vanishes (f*g*g) (Y.card+1) := d.depth.mul_linear d.linear
    exact face_zero (v.mono (Nat.le_succ _)) (v Y (Nat.lt_succ_self _))
  have := fewer p z
  have k := d.minimum
  rw [pow_add] at k
  exact sufficient (m := 20) (by omega) (by omega)

theorem second_link (hs : Family f (insert i Y) V) (p : Pivot f (insert i Y))
    (hi : i ∉ Y) (dim : finrank F V ≤ 3)
    (top : finrank F (level V ((insert i Y).card+2)) = 0)
    (r₂ : finrank F (level V ((insert i Y).card+1)) ≤ 2)
    (a : Direction f (insert i Y) g ((insert i Y).card+1)) (l : Linked f g i m) :
    Bound f (insert i Y) V := by
  have r₁ := Submodule.finrank_mono (level_le V (insert i Y).card)
  by_cases t : 2 ≤ finrank F (level V ((insert i Y).card+1))
  · obtain ⟨h,d,ind⟩ := hs.companion a.live t
    have w := isotropic_pair p a d ind (l.zero hi a) (l.zero hi d)
    rw [pow_succ] at w
    exact sufficient (m := 14) (by unfold cost; omega) (by omega)
  have := fewer p (l.zero hi a)
  have k := a.minimum
  rw [pow_succ] at k
  exact sufficient (m := 12) (by unfold cost; omega) (by omega)

theorem first_link (hs : Family f (insert i Y) V) (p : Pivot f (insert i Y))
    (hi : i ∉ Y) (dim : finrank F V ≤ 3)
    (top : finrank F (level V ((insert i Y).card+2)) = 0)
    (bad : ¬ Preserved V i (insert i Y).card) : Bound f (insert i Y) V := by
  obtain ⟨small,g,a,l,mem⟩ := hs.link bad
  have sub := level_mono V (show (insert i Y).card ≤ (insert i Y).card+1 by omega)
  have r := Submodule.finrank_mono sub
  by_cases deep : 2 ≤ finrank F (level V ((insert i Y).card+1))
  · have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
    have t : f*g ∈ level V ((insert i Y).card+1) := by
      rw [eq]
      exact ⟨mem,a.depth⟩
    exact second_link hs p hi dim top (by omega) ⟨a.toCentered,a.live,t.2⟩ l
  by_cases mid : 0 < finrank F (level V ((insert i Y).card+1))
  · obtain ⟨h,d,_⟩ := hs.exists_direction mid
    exact sufficient (m := 11) (by unfold cost; omega) (l.with_deeper hi p a d)
  by_cases two : 2 ≤ finrank F (level V (insert i Y).card)
  · obtain ⟨h,d,ind⟩ := hs.companion a.live two
    exact sufficient (m := 9) (by unfold cost; omega) (l.plane hi p a d ind)
  have := l.cost hi p a
  exact sufficient (m := 8) (by unfold cost; omega) (by omega)

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
