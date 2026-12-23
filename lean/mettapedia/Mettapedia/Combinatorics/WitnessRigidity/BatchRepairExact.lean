import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairApplication

/-!
# Zero temporary error recovers the simultaneous jump threshold
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair
variable {B t : ℕ} {p : ℕ → DiagonalRepair.State n}


open ObservationLaw

theorem clean_iff {u : DiagonalRepair.State n} (hk : 0 < k) :
    Feasible k u ∧ loss (entries n*k) u ≤ 0 ↔ Accept (entries n*k) u := by
  constructor
  · rintro ⟨hu,hl⟩
    have he : Equal u.1 u.2 link link := by
      intro z
      have hh := single_le_sum (f := discrepancy (entries n*k) u)
        (fun i _ => abs_nonneg _) (mem_univ z)
      unfold loss at hl
      have ht : discrepancy (entries n*k) u z = 0 := by
        exact le_antisymm (hh.trans (by linarith)) (abs_nonneg _)
      rw [discrepancy,abs_eq_zero,mul_eq_zero] at ht
      exact sub_eq_zero.mp (ht.resolve_left (size n hk).ne')
    have sum (v : World n → ℝ) : ∑ z, mass v link z = ∑ z, v z := by
      unfold mass
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single_of_mem (link x) (mem_univ _)]
      · simp
      intro z _ h
      simp [Ne.symm h]
    have ht : ∑ z, u.2 z = ∑ z, u.1 z := by
      rw [← sum u.1,← sum u.2]
      exact sum_congr rfl fun z _ => (he z).symm
    exact ⟨hu.fst,hu.snd,_,hu.left,hu.right,rfl,ht,readings.mpr
      ⟨two_shifts.mp ⟨hu.first,hu.second⟩,he⟩⟩
  rintro ⟨hr,hs,a,h⟩
  have he := readings.mp h.agree
  have hh := two_shifts.mpr he.1
  refine ⟨⟨h.l,h.rgt,hr,hs,hh.1,hh.2⟩,?_⟩
  have hc (z) : discrepancy (entries n*k) u z = 0 := by
    rw [discrepancy,he.2 z,sub_self,mul_zero,abs_zero]
  simp only [loss,hc,sum_const_zero,zero_div,le_refl]

theorem exact_threshold (hn : 0 < n) (hk : 0 < k) :
    (∃ h, Can n k B 0 h) ↔ 2*denom n ≤ B := by
  rw [← possible hn hk]
  constructor
  · rintro ⟨_,t,_,p,hp,hc,he⟩
    exact ⟨t,p,hp.start,hp.stop,fun i hi =>
      (clean_iff hk).mp ⟨hp.valid i hi,by simpa using he i hi⟩,hc⟩
  rintro ⟨t,p,hs,he,hv,hc⟩
  have hh (i) (hi : i ≤ t) := (clean_iff hk).mpr (hv i hi)
  exact ⟨t,t,le_rfl,p,⟨hs,he,fun i hi => (hh _ hi).1⟩,hc,
    fun i hi => by simpa using (hh _ hi).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
