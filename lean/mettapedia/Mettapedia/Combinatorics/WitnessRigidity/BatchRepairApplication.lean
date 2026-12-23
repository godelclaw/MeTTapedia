import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairPath
import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairSweep

/-!
# Batch bounds on the retained lists, including arbitrary replications
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair
variable {B t : ℕ} {p : ℕ → DiagonalRepair.State n}


def Tight (n k B r : ℕ) :=
  ∃ (t : ℕ) (p : ℕ → DiagonalRepair.State n), Revision k t p ∧
    (∀ i < t, cost (entries n*k) (p i) (p (i+1)) ≤ B) ∧
    (∀ i ≤ t, Small k r (p i))

theorem relax (h : Tight n k B r) : ∃ t, Can n k B r t := by
  obtain ⟨t,p,hp,hc,he⟩ := h
  exact ⟨t,t,le_rfl,p,hp,hc,fun i hi => (he i hi).1⟩

theorem sufficient (h : Sweep n r L 0 finish) (hk : 0 < k) (hB : 6*L ≤ B) :
    Tight n k B r := by
  obtain ⟨t,q,hs,he,hb,hm⟩ := series (repeat_sweep h hk)
  refine ⟨t,fun i => realize n k (q i),⟨?_,?_,?_⟩,?_,?_⟩
  · simpa only [hs] using initial n hk
  · simpa only [he] using final n hk
  · exact fun i hi => Inside.valid (hb i hi).2 hk
  · intro i hi
    rw [isometry n hk]
    exact_mod_cast (Nat.mul_le_mul_left 6 (hm i hi)).trans hB
  exact fun i hi => small hk (hb i hi).1

theorem necessary (hr : 0 < r) (hk : 0 < k) (h : Can (2*r+d) k B r t) :
    6 * 2^(d+1) ≤ B := by
  obtain ⟨t,_,p,hp,hc,he⟩ := h
  have hh (i : ℕ) (hi : i ≤ t) : bill (2*r+d) (record k p i) ≤ r := by
    have hu := he i hi
    rw [(hp.valid _ hi).readout.price] at hu
    exact Nat.cast_le.mp hu
  have ha : 2*r ≤ 2*r+d := by omega
  have hy : 2^(2*r) ≤ record k p t (2*r) := by
    rw [hp.endpoints hk _ ha,full,PathRepair.finish]
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
      (show (0:ℤ) ≤ 2^(2*r) by positivity)
  obtain ⟨i,hi,hu⟩ := passage _ hr (hp.beginning hk _ ha) hy hh
  have hz := (cost_bound (hp.valid i hi.le).readout
    (hp.valid (i+1) hi).readout).trans (hc i hi)
  exact (Nat.mul_le_mul_left 6 hu).trans (by unfold record; exact_mod_cast hz)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
