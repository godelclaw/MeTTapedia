import Mettapedia.Combinatorics.WitnessRigidity.PathRepairStatic
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairSufficiency

/-!
# Meeting each prescribed last-layer count separately
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


theorem respond (n : ℕ) (hk : 0 < k) {c : ℤ} (hc : 0 ≤ c) (hu : c ≤ full k n) :
    ∃ u : DiagonalRepair.State n, Feasible k u ∧ extract (entries n*k) u n = c ∧
      Small k (radius n) u := by
  obtain ⟨x,he,hi,hb,hr⟩ := fixed k n c hc hu
  refine ⟨_,Inside.valid hi hk,?_,small hk ⟨hb,hr⟩⟩
  rw [readable (reads n hk x) n le_rfl,he]

theorem request_range (n : ℕ) (hk : 0 < k) : 0 ≤ target n ∧ target n ≤ full k n := by
  have hh : 2^n ≤ full k n := by
    rw [full,finish]
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
      (show (0:ℤ) ≤ 2^n by positivity)
  exact ⟨(target_bound n).1,(target_bound n).2.le.trans hh⟩

theorem static_bound (hu : Feasible k u) (ht : extract (entries n*k) u n = target n) :
    (radius n:ℝ) ≤ loss (entries n*k) u := by
  rw [hu.readout.price]
  apply Nat.cast_le.mpr
  simpa only [ht,sub_self,Int.natAbs_zero,add_zero] using distance n (extract (entries n*k) u)

theorem static_iff (hk : 0 < k) :
    (∀ c, 0 ≤ c → c ≤ full k n → ∃ u : DiagonalRepair.State n, Feasible k u ∧
      extract (entries n*k) u n = c ∧ loss (entries n*k) u ≤ b) ↔ radius n ≤ b := by
  constructor
  · intro h
    obtain ⟨u,hu,ht,he⟩ := h (target n) (request_range n hk).1 (request_range n hk).2
    exact_mod_cast (static_bound hu ht).trans he
  intro hh c hc he
  obtain ⟨u,hu,ht,hb,_⟩ := respond n hk hc he
  exact ⟨u,hu,ht,hb.trans (Nat.cast_le.mpr hh)⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
