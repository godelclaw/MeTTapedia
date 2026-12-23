import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceSelect

/-!
# Exactly when some fixed mask is optimal for every price schedule
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {x y : I → Bool} {s t : Finset I} {w : Finset I → ℝ}

def bonus (s t u : Finset I) : ℝ := if u = s ∨ u = t then 1 else 0

omit [Fintype I] in
theorem bonus_nn (s t u : Finset I) : 0 ≤ bonus s t u := by unfold bonus; split <;> norm_num

omit [Fintype I] in
theorem bonus_le (s t u : Finset I) : bonus s t u ≤ 1 := by unfold bonus; split <;> norm_num

theorem strict_gain (h : Incompatible f s t) (hs : s.Nonempty) (ht : t.Nonempty)
    (hx : Face f x s) (hy : Face f y t) :
    ∃ u : QueryTree I Bool Bool (Fintype.card I), Fresh ∅ u ∧ Solves (Value f) u ∧
      ∀ a, total (bonus s t) (leave f a) < total (bonus s t) (omitted u) := by
  obtain ⟨u,hu,hv,he⟩ := either_mask h
  have hw : bonus s t ∅ = 0 := by simp [bonus,Ne.symm hs.ne_empty,Ne.symm ht.ne_empty]
  refine ⟨u,hu,hv,fun a => ?_⟩
  apply sum_lt_sum
  · intro z _
    rw [he]
    by_cases hz : Face f z s
    · rw [ite_eq_left hz,show bonus s t s = 1 by simp [bonus]]
      exact bonus_le ..
    by_cases hh : Face f z t
    · rw [ite_eq_right hz,show bonus s t (leave f t z) = 1 by simp [leave,hh,bonus]]
      exact bonus_le ..
    by_cases ha : Face f z a
    · have hne : a ≠ s := fun ha' => hz (ha' ▸ ha)
      have hne' : a ≠ t := fun ha' => hh (ha' ▸ ha)
      rw [leave,ite_eq_left ha,show bonus s t a = 0 by simp [bonus,hne,hne']]
      exact bonus_nn ..
    rw [leave,ite_eq_right ha,hw]
    exact bonus_nn ..
  by_cases ha : a = s
  · subst a
    have hn : ¬ Face f y s := fun hs => h y hs hy
    refine ⟨y,mem_univ _,?_⟩
    rw [he,ite_eq_right hn,leave,ite_eq_right hn,hw,leave,ite_eq_left hy]
    simp [bonus]
  refine ⟨x,mem_univ _,?_⟩
  rw [he,ite_eq_left hx,show bonus s t s = 1 by simp [bonus]]
  by_cases hh : Face f x a
  · have hn : a ≠ t := fun he => h x hx (he ▸ hh)
    simp [leave,hh,bonus,ha,hn]
  rw [leave,ite_eq_right hh,hw]
  exact zero_lt_one

theorem fixed_iff (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) : Fixed f ↔ Rigid p f d := by
  refine ⟨?_,fixed_of_rigid hp h hc hd⟩
  intro hf
  by_contra hn
  obtain ⟨s,t,hs,ht,⟨x,hx⟩,⟨y,hy⟩,hh⟩ := split hp h hc hd hn
  obtain ⟨u,_,hu,hw⟩ := strict_gain hh hs ht hx hy
  obtain ⟨a,ha⟩ := hf (bonus s t) (by simp [bonus,Ne.symm hs.ne_empty,Ne.symm ht.ne_empty])
  exact (hw a).not_ge (ha u hu)

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
