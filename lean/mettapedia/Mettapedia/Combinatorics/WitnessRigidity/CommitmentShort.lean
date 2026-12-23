import Mettapedia.Combinatorics.WitnessRigidity.CommitmentRing

/-!
# Truncation pays for one jump, split among all observers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
namespace Ring
variable {I : Type*} [Fintype I] [Nontrivial I] {m : ℕ} {j : I}
def short (m : ℕ) := uniform (labels (Fin.castSucc : Fin m → Fin (m+1)))

theorem short_law (hm : 0 < m) : Law (short m) :=
  label_law (Fin.castSucc_injective m) hm

theorem short_lists (hm : 0 < m) : Empirical m (short m) (short m) := by
  have hh : LayerTransport.Counts m (short m) := by
    have hc := LayerTransport.Counts.of_uniform
      (s := labels (Fin.castSucc : Fin m → Fin (m+1)))
    rw [label_card (Fin.castSucc_injective m)] at hc
    exact hc
  exact ⟨m,hm,le_rfl,hh,hh⟩

theorem different (m : ℕ) : short m ≠ whole m := by
  intro h
  have hp : 0 < short m (Fin.last m) := by
    rw [h]
    exact uniform_pos.mpr (mem_univ _)
  obtain ⟨i,hi⟩ := label_exists hp
  have hh : i.val = m := congrArg Fin.val hi
  omega

omit [Nontrivial I] in
theorem idle (hm : 0 < m) {i : I} (hi : i ≠ j) :
    value (short m) (short m) (share (reading m j) i) = 0 := by
  have hc := pair_list (Fin.castSucc_injective m) (Fin.castSucc_injective m)
    hm (share (reading m j) i)
  apply le_antisymm _ (share_nn (short_law hm) (short_law hm) _ _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [mul_zero]
  exact hc.trans (by simp [share,tariffs,miss,reading,hi])

omit [Nontrivial I] in
theorem jump {k : ℕ} (hk : 0 < k) (j : I) :
    share (reading (k+1) j) j (Fin.last k).castSucc 0 = 1 / Fintype.card I := by
  have he (i : I) : tariffs (reading (k+1) j) i (Fin.last k).castSucc 0 = 1 := by
    have h₁ : (Fin.last k).castSucc ≠ 0 := fun h =>
      hk.ne' (congrArg Fin.val h)
    have h₂ : finRotate (k+2) (Fin.last k).castSucc ≠ 0 := by
      change finRotate (k+2) ⟨k,_⟩ ≠ 0
      rw [finRotate_of_lt (Nat.lt_succ_self k)]
      exact fun h => (Nat.succ_ne_zero k) (congrArg Fin.val h)
    unfold tariffs miss reading
    simp only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq]
    split_ifs <;> rfl
  simp [share,count,he]

omit [Nontrivial I] in
theorem shift_price (hm : 1 < m) (j : I) :
    (m:ℝ) * value (short m) (short m) (share (reading m j) j) ≤ 1 / Fintype.card I := by
  have hu := pair_list (Fin.castSucc_injective m)
    ((Fin.castSucc_injective m).comp (finRotate m).injective) (by omega)
    (share (reading m j) j)
  rw [relabel] at hu
  apply hu.trans
  cases m with
  | zero => omega
  | succ k =>
    rw [sum_eq_single (Fin.last k)]
    · rw [Function.comp_apply,finRotate_last]
      exact (jump (show 0 < k by omega) j).le
    · rintro ⟨i,hi⟩ _ hne
      have hh : i < k := by
        have hn : i ≠ k := fun he => hne (Fin.ext he)
        omega
      have he : finRotate (k+2) (Fin.castSucc (⟨i,hi⟩ : Fin (k+1))) =
          Fin.castSucc (finRotate (k+1) ⟨i,hi⟩) := by
        rw [finRotate_of_lt hh,Fin.castSucc_mk,finRotate_of_lt hi]
        rfl
      simp only [share,tariffs,miss,reading,Sum.elim_inl,Sum.elim_inr,ite_true,
        Function.comp_apply,he,zero_div]
    · simp

end Ring

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
