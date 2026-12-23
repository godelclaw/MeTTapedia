import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Splitting an array along an internal motion that has zero total
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

variable {E : Type*} [Fintype E] {u d : E → ℝ}

theorem split_moves (hu : ∀ i, 0 ≤ u i) (hs : Uses u d) (hd : ∑ i, d i = 0)
    (hn : d ≠ 0) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Smaller u (u + (-r) • d) ∧ Smaller u (u + s • d) := by
  obtain ⟨r,hr,h₁⟩ := endpoint hu hs (signed d hd hn)
  have he : Uses u (-d) := fun i h => by simp [hs i h]
  obtain ⟨s,hp,h₂⟩ := endpoint hu he (signed (-d) (by simp [sum_neg_distrib,hd])
    (neg_ne_zero.mpr hn))
  exact ⟨r,s,hr,hp,h₁,by simpa using h₂⟩

omit [Fintype E] in
theorem recover (u d : E → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (s/(r+s)) • (u + (-r) • d) + (r/(r+s)) • (u + s • d) = u := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
