import Mettapedia.Combinatorics.WitnessRigidity.EnergyTight

/-!
# The signed alphabet for the seven allowed pairs

Each valid pair has weight two. Both invalid pairs have weight minus
one. The maximal amplitudes are attained at the zero functional.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

abbrev Site := F × F

def good (p : Site) := p.1 = 0 → p.2 = 0

instance (p : Site) : Decidable (good p) := by unfold good; infer_instance

def score (p : Site) : ℤ := if good p then 2 else -1

def majorant (d : Site) : ℤ :=
  if d.1 = 0 then if d.2 = 0 then 30 else 21 else 12

theorem total : ∑ d, majorant d = 144 := by decide
theorem live : (∑ p : Site, if good p then (1:ℤ) else 0) = 7 := by decide

def form (a b : F) : Site →ₗ[F] F :=
  a • LinearMap.fst F F F + b • LinearMap.snd F F F

theorem form_eq (l : Site →ₗ[F] F) : l = form (l (1,0)) (l (0,1)) := by
  ext <;> simp [form]

set_option maxHeartbeats 1800000 in
theorem table (d : Site) (a b : F) :
    0 < |amp score d (form a b)| ∧
    |amp score d (form a b)| ≤ majorant d ∧
    (d.1 = 0 → |amp score d (form a b)| = majorant d → a = 0 ∧ b = 0) ∧
    ∀ c, (∑ x, score (x+d) * score (x-d) * tr (c + form a b x)) =
      amp score d (form a b) * tr c := by
  revert d a b
  decide

theorem envelope : Envelope score majorant := by
  intro d l
  rw [form_eq l]
  exact ⟨(table ..).2.1,(table ..).2.2.2⟩

theorem nonzero (d : Site) (l : Site →ₗ[F] F) : 0 < |amp score d l| := by
  rw [form_eq l]
  exact (table ..).1

theorem flat {d : Site} (z : d.1 = 0) {l : Site →ₗ[F] F}
    (eq : |amp score d l| = majorant d) : l = 0 := by
  rw [form_eq l] at eq ⊢
  obtain ⟨a,b⟩ := (table ..).2.2.1 z eq
  rw [a,b]
  simp [form]

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
