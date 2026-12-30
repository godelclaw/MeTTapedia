import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLower
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthDual

/-!
# Minimum gate count under either sign convention
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

open Filter Topology

variable {n h : ℕ} {ε η z : ℝ} {unnegated : Bool}

theorem optimum_dual (n : ℕ) :
    optimum true unnegated ε η n = optimum false unnegated η ε n := by
  rw [optimum,swap,optimum]

theorem present (hn : 0 < n) (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1) :
    ∃ h ∈ sizes false unnegated ε η n, log (h:ℝ) ≤ ceiling n ε (1-η) := by
  obtain ⟨W,K,iW,iK,T,B,ht,hb,hl⟩ := build hn he hh hg
  refine ⟨_,⟨W,K,iW,iK,T,B,fun _ => ht,hb,rfl⟩,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using hl

theorem attained (hn : 0 < n) (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1) :
    optimum false unnegated ε η n ∈ sizes false unnegated ε η n := by
  obtain ⟨h,hh,_⟩ := present (unnegated := unnegated) hn he hh hg
  exact Nat.sInf_mem ⟨h,hh⟩

theorem upper_size (hn : 0 < n) (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1) :
    log (optimum false unnegated ε η n) ≤ ceiling n ε (1-η) := by
  obtain ⟨h,ha,hl⟩ := present (unnegated := unnegated) hn he hh hg
  have hp : 0 < optimum false unnegated ε η n := by
    obtain ⟨W,K,_,_,_,_,_,_,hc⟩ := attained (unnegated := unnegated) hn he hh hg
    rw [← hc]
    omega
  apply le_trans _ hl
  apply log_le_log (by positivity)
  exact_mod_cast Nat.sInf_le ha

theorem lower_size (hn : 0 < n) (he : 0 < ε) (hh : 0 < η) (hg : ε+η < 1)
    (hl : Lower ε η z n) :
    z * log n ≤ log (optimum false unnegated ε η n) := by
  obtain ⟨W,K,_,_,T,B,_,hb,hc⟩ := attained (unnegated := unnegated) hn he hh hg
  rw [← hc]
  simpa only [Nat.cast_add,Nat.cast_one] using hl (Fintype.card_fin n) T B hb

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
