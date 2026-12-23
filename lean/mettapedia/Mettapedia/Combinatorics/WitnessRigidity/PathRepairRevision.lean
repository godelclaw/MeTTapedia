import Mettapedia.Combinatorics.WitnessRigidity.PathRepairRequest
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairThreshold

/-!
# When bounded edits can reach the optimum under a discrepancy budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def Can (n k B b h : ℕ) :=
  ∃ t ≤ h, ∃ p : ℕ → DiagonalRepair.State n, Revision k t p ∧
    (∀ i < t, cost (entries n*k) (p i) (p (i+1)) ≤ B) ∧
    (∀ i ≤ t, loss (entries n*k) (p i) ≤ b)

theorem dynamic_iff {B : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hB : B < 12) :
    Can n k B b h ↔ 6 ≤ B ∧ radius n+1 ≤ b ∧ ticks n k ≤ h := by
  constructor
  · rintro ⟨t,ht,p,hp,hc,hl⟩
    have hu : localMoves k t p := fun i hi => (hc i hi).trans_lt (by exact_mod_cast hB)
    obtain ⟨i,hi,he⟩ := hp.edit hk
    obtain ⟨j,hj,he'⟩ := hp.peak hn hk hu
    exact ⟨by exact_mod_cast he.trans (hc i hi),by exact_mod_cast he'.trans (hl j hj),
      (hp.minimum_time hk hu).trans ht⟩
  rintro ⟨he,hb,ht⟩
  obtain ⟨p,hp,hc,hl⟩ := achieve n hk
  exact ⟨_,ht,p,hp,fun i hi => (hc i hi).trans_le (by exact_mod_cast he),
    fun i hi => (hl _ hi).1.trans (Nat.cast_le.mpr hb)⟩

theorem separation (hn : 2 ≤ n) (hk : 0 < k) :
    (∀ c, 0 ≤ c → c ≤ full k n → ∃ u : DiagonalRepair.State n, Feasible k u ∧
      extract (entries n*k) u n = c ∧ Small k (radius n) u) ∧
    (∀ h, ¬ Can n k 11 (radius n) h) ∧ Can n k 6 (radius n+1) (ticks n k) :=
  ⟨fun _ => respond n hk,fun _ h => Nat.not_succ_le_self _ ((dynamic_iff hn hk
    (by decide)).mp h).2.1,(dynamic_iff hn hk (by decide)).mpr ⟨le_rfl,le_rfl,le_rfl⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
