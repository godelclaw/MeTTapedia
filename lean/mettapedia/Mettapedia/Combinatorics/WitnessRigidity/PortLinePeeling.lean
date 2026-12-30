import Mettapedia.Combinatorics.WitnessRigidity.PrivateWidth

/-!
# Weighted neighborhoods and a private family with ordered prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead PrivateFaces Priced
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y : Type*}

/-- Each row chooses one incident continuation whose total mass is at most r.
Removing the entire neighborhood buys one row at a fresh price. -/
theorem thin {B : Type*} [AddCommMonoid B] [PartialOrder B] [IsOrderedAddMonoid B]
    {R : Y → X → Prop} {S : Finset Y} {w : Y → B} {r : B}
    (hw : ∀ y, 0 ≤ w y)
    (h : ∀ y ∈ S, ∃ x, R y x ∧ ∑ z ∈ S.filter (R · x), w z ≤ r) :
    ∃ T ⊆ S, ∃ p : Y → ℕ, Private R (fixed p) T ∧ ∑ z ∈ S, w z ≤ T.card • r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h₀|⟨y,hy⟩
    · subst S
      exact ⟨∅,by simp,fun _ => 0,by simp [Private],by simp⟩
    obtain ⟨x,hx,hb⟩ := h y hy
    let V := S.filter fun z => ¬ R z x
    have hu : V ⊆ S := filter_subset _ _
    have hn : y ∉ V := fun hv => (mem_filter.mp hv).2 hx
    have hv : V ⊂ S := ⟨hu,fun h' => hn (h' hy)⟩
    have hm (z) (hz : z ∈ V) : ∃ t, R z t ∧ ∑ u ∈ V.filter (R · t), w u ≤ r := by
      obtain ⟨t,ht,he⟩ := h z (hu hz)
      exact ⟨t,ht,le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hu)
        fun u _ _ => hw u) he⟩
    obtain ⟨T,ht,p,hp,hl⟩ := ih V hv hm
    have ha : y ∉ T := fun hy' => hn (ht hy')
    let q := fun z => if z = y then T.sup p + 1 else p z
    have hq (z) (hz : z ∈ T) : q z = p z :=
      ite_eq_right (show z ≠ y by rintro rfl;contradiction)
    refine ⟨insert y T,insert_subset hy (ht.trans hu),q,?_,?_⟩
    · intro z hz'
      rcases mem_insert.mp hz' with rfl|hz
      · exact ⟨x,hx,fun a ha' hr _ => (mem_insert.mp ha').resolve_right
          (fun hu' => (mem_filter.mp (ht hu')).2 hr)⟩
      obtain ⟨t,hr,he⟩ := hp z hz
      refine ⟨t,hr,fun a ha' h' h'' => ?_⟩
      change q a ≤ q z at h''
      rw [hq _ hz] at h''
      rcases mem_insert.mp ha' with rfl|ha'
      · simp only [q,ite_eq_left rfl] at h''
        exact (Nat.not_succ_le_self _ (h''.trans (le_sup hz))).elim
      rw [hq _ ha'] at h''
      exact he _ ha' h' h''
    · rw [card_insert_of_notMem ha,succ_nsmul,add_comm,← sum_filter_add_sum_filter_not
        S (R · x) w]
      exact add_le_add hb hl

theorem thin_card {R : Y → X → Prop} {S : Finset Y} {r : ℕ}
    (h : ∀ y ∈ S, ∃ x, R y x ∧ (S.filter (R · x)).card ≤ r) :
    ∃ T ⊆ S, ∃ p : Y → ℕ, Private R (fixed p) T ∧ S.card ≤ T.card * r := by
  simpa only [smul_eq_mul,sum_const,nsmul_eq_mul,mul_one] using
    thin (R := R) (S := S) (r := r) (w := fun _ => 1) (fun _ => Nat.zero_le _)
      (by simpa using h)

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
