import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityExpose

/-!
# An exposed budget can be tight only on its indicator ray
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

def OnRay (s : Finset I) (p : I → ℝ) :=
  ∃ u : ℝ, 0 < u ∧ p = cut s (fun _ => u)

omit [Fintype I] in
theorem Exposes.bound (h : Exposes r w s ε) (t : Finset I) :
    inside r w t ≤ ∑ i ∈ t, ε i := by
  by_cases he : t = s
  · rw [he,h.tight]
  rcases t.eq_empty_or_nonempty with h0|hn
  · simp [h0,inside]
  exact (h.strict t hn he).le

omit [Fintype I] in
theorem Exposes.strict_on (h : Exposes r w s ε) (hp : ∀ i, 0 ≤ p i)
    {t : Finset I} (ht : ∀ i ∈ t, 0 < p i) (hs : t.Nonempty) (he : t ≠ s) :
    damage r w (cut t p) < cost t p ε := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image t p hs
  have hb := sum_layers (s := t.erase j) (fun u _ => h.bound u) (rest_nonneg hmin)
  rw [cut_rest] at hb
  rw [damage_layer r w hp hmin,cost_layer hj]
  exact add_lt_add_of_le_of_lt hb (mul_lt_mul_of_pos_left (h.strict t hs he) (ht j hj))

def active (p : I → ℝ) := univ.filter (fun i => 0 < p i)

theorem mem_active (p : I → ℝ) (i : I) : i ∈ active p ↔ 0 < p i := by simp [active]

theorem cut_active (hp : ∀ i, 0 ≤ p i) : cut (active p) p = p := by
  funext i
  unfold cut
  split
  · rfl
  next hi => exact le_antisymm (hp i) (not_lt.mp (mt (mem_active p i).mpr hi))

theorem cost_of_cut (s : Finset I) (p ε : I → ℝ) :
    cost univ (cut s p) ε = cost s p ε := by
  simp [cost,cut,ite_mul]

theorem Exposes.support (h : Exposes r w s ε) (hp : ∀ i, 0 ≤ p i)
    (hz : p ≠ 0) (he : cost univ p ε ≤ damage r w p) : active p = s := by
  by_contra hn
  have hs : (active p).Nonempty := by
    by_contra! hh
    have hc := cut_active hp
    simp [hh,cut,funext_iff] at hc
    exact hz (funext fun i => (hc i).symm)
  have hh := h.strict_on hp (fun i hi => (mem_active p i).mp hi) hs hn
  rw [← cost_of_cut,cut_active hp] at hh
  exact hh.not_ge he

theorem Exposes.ray (h : Exposes r w s ε) (hp : ∀ i, 0 ≤ p i)
    (hz : p ≠ 0) (he : cost univ p ε ≤ damage r w p) : OnRay s p := by
  have ht := h.support hp hz he
  have hc : cut s p = p := by rw [← ht,cut_active hp]
  have hs : s.Nonempty := by
    by_contra! hh
    simp [hh,cut,funext_iff] at hc
    exact hz (funext fun i => (hc i).symm)
  obtain ⟨j,hj,hmin⟩ := exists_min_image s p hs
  have hg := damage_layer r w hp hmin
  rw [hc,h.tight] at hg
  have hf := cost_layer hj p ε
  rw [← cost_of_cut s,hc] at hf
  have hq : rest s p (p j) = 0 := by
    by_contra hn
    have hh : cost univ (rest s p (p j)) ε ≤ damage r w (rest s p (p j)) := by
      rw [hf,hg,add_le_add_iff_right] at he
      rwa [← cost_of_cut,cut_rest] at he
    have ha := h.support (rest_nonneg hmin) hn hh
    have hj' := (mem_active _ j).mp (ha.symm ▸ hj)
    simp [rest] at hj'
  refine ⟨p j,(mem_active p j).mp (ht.symm ▸ hj),?_⟩
  funext i
  have hm := congrFun hq i
  have hk := congrFun hc i
  by_cases hi : i ∈ s
  · simpa [rest,cut,hi,sub_eq_zero] using hm
  simpa [cut,hi] using hk.symm

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
