import MettapediaNS.CIVPotentialLift

/-!
# An explicit countable cylinder cover below a fixed time

Compact time intervals and spatial balls exhaust the negative-time
domain used by the actual limit construction. Their open time interiors
cover each earlier time together with every compact spatial set. No open
cover assertion includes the terminal time itself.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAncientCylinders

open Set Metric
open CIVPotentialLift
open scoped Topology

def time (T : ℝ) (k : ℕ) : Set ℝ := Icc (T - ((k : ℝ) + 1)) T

def interiorTime (T : ℝ) (k : ℕ) : Set ℝ := Ioo (T - ((k : ℝ) + 1)) T

def spatial (k : ℕ) : Set LiftSpace := closedBall 0 ((k : ℝ) + 1)

def cylinder (T : ℝ) (k : ℕ) : Set (ℝ × LiftSpace) := time T k ×ˢ spatial k

theorem time_compact (T : ℝ) (k : ℕ) : IsCompact (time T k) := isCompact_Icc

theorem spatial_compact (k : ℕ) : IsCompact (spatial k) := isCompact_closedBall _ _

theorem cylinder_compact (T : ℝ) (k : ℕ) : IsCompact (cylinder T k) :=
  (time_compact T k).prod (spatial_compact k)

theorem interiorTime_open (T : ℝ) (k : ℕ) : IsOpen (interiorTime T k) := isOpen_Ioo

theorem interiorTime_subset (T : ℝ) (k : ℕ) : interiorTime T k ⊆ time T k := Ioo_subset_Icc_self

theorem cylinder_time_le (T : ℝ) (k : ℕ) (p : ℝ × LiftSpace)
    (hp : p ∈ cylinder T k) : p.1 ≤ T := hp.1.2

/-- One cylinder contains the chosen earlier time and the whole compact
spatial set, as required by the common weak-derivative reconstruction. -/
theorem cover_time_compacts (T t : ℝ) (ht : t ∈ Iio T)
    (S : Set LiftSpace) (hS : IsCompact S) :
    ∃ k, t ∈ interiorTime T k ∧ S ⊆ spatial k := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun x : LiftSpace => x)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T - t) A)
  have hkt : T - t < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkA : A < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨k, ⟨by linarith, ht⟩, ?_⟩
  intro x hx
  change dist x 0 ≤ (k : ℝ) + 1
  rw [dist_zero_right]
  exact (hA x hx).trans (by linarith)

/-- Every compact space-time support below T lies in one of the actual
observation cylinders, including supports meeting the spatial axis. -/
theorem compact_subset_cylinder {T : ℝ} {S : Set (ℝ × LiftSpace)}
    (hS : IsCompact S) (hST : ∀ p ∈ S, p.1 ≤ T) :
    ∃ k, S ⊆ cylinder T k := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun p : ℝ × LiftSpace => p)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T + A) A)
  have hkt : T + A < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkA : A < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨k, ?_⟩
  intro p hp
  have ht0 : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have ht : |p.1| ≤ A := ht0.trans (hA p hp)
  have hx : ‖p.2‖ ≤ A := (norm_snd_le p).trans (hA p hp)
  refine ⟨⟨?_, hST p hp⟩, ?_⟩
  · change T - ((k : ℝ) + 1) ≤ p.1
    linarith [(abs_le.mp ht).1]
  · change dist p.2 0 ≤ (k : ℝ) + 1
    rw [dist_zero_right]
    linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVAncientCylinders
