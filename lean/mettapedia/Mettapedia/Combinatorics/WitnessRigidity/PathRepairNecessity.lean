import Mettapedia.Combinatorics.WitnessRigidity.PathRepairRetraction

/-!
# Sharp time and peak error obstructions for local revisions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}
variable {p : ℕ → DiagonalRepair.State n}


structure Revision (k h : ℕ) (p : ℕ → DiagonalRepair.State n) : Prop where
  start : p 0 = segment n 0
  stop : p h = segment n (step n)
  valid : ∀ i ≤ h, Feasible k (p i)

def localMoves (k h : ℕ) (p : ℕ → DiagonalRepair.State n) :=
  ∀ i < h, cost (entries n*k) (p i) (p (i+1)) < 12

def record (k : ℕ) (p : ℕ → DiagonalRepair.State n) (i : ℕ) :=
  extract (entries n*k) (p i)

theorem Revision.beginning (hp : Revision k h p) (hk : 0 < k) (i : ℕ) (hi : i ≤ n) :
    record k p 0 i = 0 := by
  rw [record,hp.start,← initial n hk,readable (reads n hk 0) i hi]
  rfl

theorem Revision.endpoints (hp : Revision k h p) (hk : 0 < k) (i : ℕ) (hi : i ≤ n) :
    record k p h i = full k i := by
  rw [record,hp.stop,← final n hk,readable (reads n hk _) i hi]

theorem Revision.unit (hp : Revision k h p) (hl : localMoves k h p) (i : ℕ) (hi : i < h) :
    Near n (record k p i) (record k p (i+1)) :=
  near_of_budget (hp.valid i hi.le).readout (hp.valid (i+1) hi).readout (hl _ hi)

theorem Revision.minimum_time (hp : Revision k h p) (hk : 0 < k) (hl : localMoves k h p) :
    ticks n k ≤ h :=
  time_bound (hp.beginning hk) (hp.endpoints hk) (hp.unit hl)

theorem Revision.peak (hp : Revision k h p) (hn : 2 ≤ n) (hk : 0 < k) (hl : localMoves k h p) :
    ∃ i ≤ h, (↑(radius n+1):ℝ) ≤ loss (entries n*k) (p i) := by
  have he : 2^n ≤ record k p h n := by
    rw [hp.endpoints hk _ le_rfl,full,finish]
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
      (show (0:ℤ) ≤ 2^n by positivity)
  obtain ⟨i,hi,hu⟩ :=
    crossing hn (record k p) (hp.beginning hk n le_rfl) he (hp.unit hl)
  refine ⟨i,hi,?_⟩
  rw [(hp.valid _ hi).readout.price]
  exact Nat.cast_le.mpr hu

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
