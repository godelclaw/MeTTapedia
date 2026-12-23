import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairExact

/-!
# The least batch size for every temporary discrepancy budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair
variable {B t : ℕ} {p : ℕ → DiagonalRepair.State n}


def threshold (n r : ℕ) :=
  if r = 0 then 2*denom n else if radius n < r then 6 else 6*2^(n-2*r+1)

theorem required (hn : 2 ≤ n) (hk : 0 < k) (h : Can n k B r t) :
    threshold n r ≤ B := by
  unfold threshold
  split
  · rename_i hr
    subst r
    exact (exact_threshold (by omega) hk).mp ⟨_,h⟩
  rename_i hr
  split
  · obtain ⟨t,_,p,hp,hc,_⟩ := h
    obtain ⟨i,hi,hu⟩ := hp.edit hk
    exact_mod_cast hu.trans (hc i hi)
  rename_i he
  by_cases hu : 2*r ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_sub_cancel_left]
    exact necessary (by omega) hk h
  rw [Nat.sub_eq_zero_of_le (by omega)]
  by_contra! hh
  have hb : B < 12 := by omega
  have ht := ((dynamic_iff hn hk hb).mp h).2.1
  omega

theorem positive_upper (hr : 0 < r) (hk : 0 < k) (h : threshold n r ≤ B) :
    Tight n k B r := by
  rw [threshold,ite_eq_right hr.ne'] at h
  split at h
  · rename_i hl
    obtain ⟨q,hq,hc,he⟩ := achieve n hk
    refine ⟨_,q,hq,fun i hi => (hc i hi).trans_le (by exact_mod_cast h),?_⟩
    exact fun i hi => ⟨(he i hi).1.trans (Nat.cast_le.mpr hl),(he i hi).2⟩
  rename_i hl
  by_cases he : 2*r ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_sub_cancel_left] at h
    exact sufficient (sweep hr d) hk h
  rw [Nat.sub_eq_zero_of_le (by omega)] at h
  rw [show n = 2*r-1 by unfold radius at hl; omega]
  exact sufficient (odd hr) hk h

theorem threshold_iff (hn : 2 ≤ n) (hk : 0 < k) :
    (∃ h, Can n k B r h) ↔ threshold n r ≤ B := by
  constructor
  · rintro ⟨t,ht⟩
    exact required hn hk ht
  intro h
  by_cases hr : r = 0
  · subst r
    rw [exact_threshold (by omega) hk]
    simpa [threshold] using h
  exact relax (positive_upper (by omega) hk h)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
