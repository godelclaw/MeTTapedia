import Mettapedia.Combinatorics.WitnessRigidity.ServiceOrder

/-!
# Interpolation across a strict threshold in at most two coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}

def switchAt (a b : Fin n → Z) (t : Finset (Fin n)) (i : Fin n) :=
  if i ∈ t then b i else a i

theorem switch_erase {i : Fin n} {t : Finset (Fin n)} (hi : i ∈ t) :
    switchAt a b (t.erase i) = Function.update (switchAt a b t) i (a i) ∧
    Function.update (switchAt a b (t.erase i)) i (b i) = switchAt a b t := by
  constructor <;> funext j <;> by_cases he : j = i
  all_goals first | subst j; simp [switchAt,hi] | simp [switchAt,he]

theorem weight_update (a : Fin n → Z) (i : Fin n) (z : Z) :
    weight n w (Function.update a i z) =
      w z * ∏ j ∈ univ.erase i, w (a j) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem weight_change (hw : ∀ z, 0 ≤ w z) (i : Fin n) (z : Z)
    (ht : weight n w (Function.update a i z) < weight n w a) :
    w z < w (a i) := by
  by_contra! hh
  apply ht.not_ge
  rw [weight_update]
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_mul_of_nonneg_right hh (prod_nonneg fun _ _ => hw _)

theorem weight_raise (hw : ∀ z, 0 ≤ w z) (i : Fin n) (z : Z)
    (ha : 0 < weight n w a) (hz : w (a i) < w z) :
    weight n w a < weight n w (Function.update a i z) := by
  rw [weight_update]
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  apply mul_lt_mul_of_pos_right hz
  exact prod_pos fun j _ =>
    lt_of_le_of_ne (hw _) (Ne.symm (prod_ne_zero_iff.mp ha.ne' j (mem_univ _)))

/-- The pivot is above the threshold, or exactly on it with a single
incoming coordinate move from strictly above. One further move suffices. -/
theorem interpolate {R : Fin n → Z → Z → Prop}
    (hw : ∀ z, 0 ≤ w z) (ha : k < weight n w a) (hb : weight n w b < k)
    (hr : ∀ i, R i (a i) (b i)) :
    ∃ (y : Fin n → Z), ∃ i z, weight n w (Function.update y i z) < k ∧ R i (y i) z ∧
      (k < weight n w y ∨ (weight n w y = k ∧
        ∃ j ≠ i, ∃ t, k < weight n w (Function.update y j t) ∧ R j t (y j))) := by
  have hk : 0 < k := lt_of_le_of_lt (prod_nonneg fun _ _ => hw _) hb
  let f (t : Finset (Fin n)) := weight n w (switchAt a b t)
  have he : k < f ∅ := by simpa [f,weight,switchAt] using ha
  have hu : f univ < k := by simpa [f,weight,switchAt] using hb
  let l := univ.filter (fun t => f t < k)
  obtain ⟨t,ht,hm⟩ := exists_min_image l card ⟨univ,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hl := (mem_filter.mp ht).2
  have hs (i) (hi : i ∈ t) : k ≤ f (t.erase i) :=
    le_of_not_gt fun h => (card_erase_lt_of_mem hi).not_ge
      (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show t ≠ ∅ from fun h =>
    (show f ∅ < k by rwa [h] at hl).not_ge he.le)
  let y := switchAt a b (t.erase i)
  refine ⟨y,i,b i,?_,by simpa [y,switchAt] using hr i,?_⟩
  · unfold y
    rw [(switch_erase hi).2]
    exact hl
  rcases (hs i hi).eq_or_lt with htie|h
  · refine Or.inr ⟨htie.symm,?_⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show t.erase i ≠ ∅ from fun h =>
      he.ne (htie.trans (congrArg f h)))
    have hh := (mem_erase.mp hj).2
    have hc : weight n w (Function.update (switchAt a b (t.erase j)) j (b j)) <
        weight n w (switchAt a b (t.erase j)) := by
      rw [(switch_erase hh).2]
      exact hl.trans_le (hs j hh)
    have hj' : y j = b j := by simp [y,switchAt,hj]
    refine ⟨j,(mem_erase.mp hj).1,a j,?_,by rw [hj']; exact hr j⟩
    have hl' : 0 < weight n w y := hk.trans_eq htie
    apply lt_of_eq_of_lt htie
    apply weight_raise hw _ _ hl'
    rw [hj']
    simpa [switchAt] using weight_change hw _ _ hc
  exact Or.inl h

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
