import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthTail

/-!
# A product bound using distinct initially compatible terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

theorem successor (hp : 0 ≤ p) (hp' : p ≤ 1) {y : W} (hy : y ∈ C)
    (ht : Fits (T y) (upper s)) (hf : 0 < fail p T C s) :
    ∃ q, Refines q s ∧ zeros q = zeros s + 1 ∧ ¬ Live q (T y) ∧
      0 < fail p T C q ∧ fail p T C s ≤ (1-p^width s (T y))*fail p T C q := by
  let V := univ.filter (fun q => Refines q s ∧ zeros q = zeros s + 1 ∧ ¬ Live q (T y))
  have hv : V.Nonempty := by
    by_contra hn
    have hh := one_test (a := 0) hp hp' hy ht (fun q hq hz hd =>
      (hn ⟨q,mem_filter.mpr ⟨mem_univ _,hq,hz,hd⟩⟩).elim)
    rw [mul_zero] at hh
    exact hf.not_ge hh
  obtain ⟨q,hq,hm⟩ := exists_max_image V (fail p T C) hv
  have hh := one_test hp hp' hy ht (fun u hu hz hd =>
    hm u (mem_filter.mpr ⟨mem_univ _,hu,hz,hd⟩))
  obtain ⟨hq,hz,hd⟩ := (mem_filter.mp hq).2
  exact ⟨q,hq,hz,hd,pos_of_mul_pos_right (hf.trans_le hh) (decays hp hp' _).1,hh⟩

/-- A positive failure probability admits a certificate of distinct terms.
Overlap and later activation of negative literals are unrestricted. -/
theorem product_bound (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : ∀ q, Refines q s → zeros q < zeros s + d → DNF T C (upper q))
    (hf : 0 < fail p T C s) :
    ∃ S : Finset W, S ⊆ C ∧ S.card = d ∧ (∀ y ∈ S, Live s (T y)) ∧
      fail p T C s ≤ ∏ y ∈ S, (1-p^width s (T y)) := by
  induction d generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp,by simpa using fail_le hp hp' T C s⟩
  | succ d ih =>
    obtain ⟨y,hy,hu⟩ := ht s (.refl s) (by omega)
    obtain ⟨q,hq,hz,hd,hf',ha⟩ := successor hp hp' hy hu hf
    obtain ⟨S,hs,hc,hl,he⟩ := ih (s := q)
      (fun r hr hv => ht r (hr.trans hq) (by omega)) hf'
    have hn : y ∉ S := fun hy => hd (hl y hy)
    refine ⟨insert y S,insert_subset hy hs,(card_insert_of_notMem hn).trans (by rw [hc]),?_,?_⟩
    · intro z hv
      rcases mem_insert.mp hv with rfl|hz
      · exact ⟨_,upper_fits s,hu⟩
      exact (hl z hz).restrict hq
    · rw [prod_insert hn]
      apply ha.trans
      apply mul_le_mul_of_nonneg_left _ (decays hp hp' _).1
      exact he.trans (prod_le_prod₀ (fun _ _ => (decays hp hp' _).1)
        (fun _ _ => sub_le_sub_left (pow_le_pow_of_le_one hp hp' (hq.width _)) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
