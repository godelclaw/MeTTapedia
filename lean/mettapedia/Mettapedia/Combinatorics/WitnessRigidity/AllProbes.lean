import Mettapedia.Combinatorics.WitnessRigidity.CubicProbe

/-!
# Least fixed coefficient sets at every support budget

Fix a nonzero leading term. A single explicit set of coefficient queries
is necessary and sufficient, both for the support and for the signed
table. At one layer the last class enters one unit later than the
volume bound predicts.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

omit [DecidableEq ι] in
theorem Separates.mono (h : Separates D T B) (le : B ≤ n) : Separates D T n := by
  obtain ⟨f,g,⟨a,b,c⟩,⟨u,v,w⟩,p,e⟩ := h
  exact ⟨f,g,⟨a,b,c.trans le⟩,⟨u,v,w.trans le⟩,p,e⟩

theorem line_price (sz : T.card+(k+1) = D.card)
    (out : ¬T ⊆ D) (price : Affordable Dᶜ.card k (T \ D).card B)
    (room : (T \ D).card < Dᶜ.card ∨ (T \ D).card ≤ 2) :
    Separates D T B := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬D ⊆ T from
    fun h => by have := card_le_card h; omega)
  obtain ⟨hd,nt⟩ := mem_sdiff.mp hi
  have same : T \ D.erase i = T \ D := by
    ext x
    by_cases hj : x = i
    · simp [hj,nt]
    simp [hj]
  have p := card_pos.mpr (sdiff_nonempty.mpr out)
  have c := card_erase_of_mem hd
  have d : (D.erase i)ᶜ.card = Dᶜ.card + 1 := by
    rw [card_compl,card_compl]
    have := card_le_univ D
    omega
  have t : Tᶜ.card = Dᶜ.card+k+1 := by
    rw [card_compl,card_compl]
    have := card_le_univ D
    omega
  rw [← insert_erase hd]
  apply oriented_pair (notMem_erase i D) nt (by omega) (by rw [same]; omega)
  · intro j h
    have e := volume (D.erase i) T
    rw [same,d,pow_succ] at e
    rw [d,t,pow_succ,pow_succ] at h
    unfold Affordable at price
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (T \ D).card)
    linarith [congrArg (2^(T \ D).card * ·) h]
  have u := overlap (D.erase i) T
  rw [same,d] at u
  rw [same]
  omega

theorem band_needed (h : T ∈ band D k B) (pos : 1 ≤ k)
    (floor : 2^(Dᶜ.card+k) ≤ B) : Separates D T B := by
  rcases mem_union.mp h with u|u
  · exact ((least_dyadic D pos).needed T (mem_union_left _ u)).mono floor
  obtain ⟨sz,price,exception⟩ := (mem_filter.mp u).2
  by_cases sub : T ⊆ D
  · apply striped_pair sub (fun e => by rw [e] at sz; omega)
    have t : Tᶜ.card = Dᶜ.card+k+1 := by
      rw [card_compl,card_compl]
      have := card_le_univ D
      omega
    rw [t,pow_succ]
    omega
  by_cases cheap : 2^Dᶜ.card + 2^(Dᶜ.card+k) ≤ B
  · exact shifted_price (by omega) sub (by omega) cheap
  by_cases room : (T \ D).card < Dᶜ.card ∨ (T \ D).card ≤ 2
  · exact line_price sz sub price room
  have v := overlap D T
  have e : (T \ D).card = Dᶜ.card := by omega
  have high : 2 ≤ k := by
    by_contra n
    have z := exception (by omega) e (by omega)
    rw [show k = 1 by omega,pow_succ] at cheap
    omega
  have full : D ∪ T = univ := by
    have t := card_eq_zero.mp (show (D ∪ T)ᶜ.card = 0 by omega)
    simpa using congrArg compl t
  apply cubic_pair high sz sub full
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos Dᶜ.card)
  rw [Nat.mul_add _ B, mul_one]
  rwa [e] at price

theorem least_band (pos : 1 ≤ k) (floor : 2^(Dᶜ.card+k) ≤ B)
    (ceil : B < 2^(Dᶜ.card+k+1)) : Least D B (band D k B) :=
  ⟨band_fixes ceil,fun _ h => band_needed h pos floor⟩

/-- All mandatory positions, given the location and value of one leading coefficient. -/
def schedule (D : Finset ι) (B : ℕ) :=
  if B < 2^Dᶜ.card then ∅
  else if B < 2 * 2^Dᶜ.card then budget_probes D B
  else band D (Nat.log 2 B - Dᶜ.card) B

theorem least_all (D : Finset ι) (B : ℕ) : Least D B (schedule D B) := by
  unfold schedule
  split
  · rename_i low
    refine ⟨?_,by simp⟩
    intro f g hd _ ne _ w _ _
    have := (leading_pivot hd ne).minimum
    rw [weight_twist] at this
    omega
  rename_i floor
  split
  · exact least_below (by omega) (by assumption)
  rename_i high
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(Dᶜ.card+1) ≤ B by rw [pow_succ]; omega)
  apply least_band (by omega) <;> rw [show Dᶜ.card + (Nat.log 2 B - Dᶜ.card) = Nat.log 2 B by omega]
  · exact Nat.pow_log_le_self _ (by have := Nat.two_pow_pos Dᶜ.card; omega)
  exact Nat.lt_pow_succ_log_self (by decide) _

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
