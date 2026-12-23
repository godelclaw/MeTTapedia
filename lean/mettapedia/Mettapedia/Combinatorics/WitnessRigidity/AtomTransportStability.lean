import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportNormalize
import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportSubtract
import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportSharp

/-!
# All near-extremizers are close to one of the two exact maximizing pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n : ℕ} {p q : World n → ℝ}

theorem anchor (p q : World n → ℝ) :
    ∃ (b : Bool) (a : ℝ), 0 ≤ a ∧
      (p - a • pop n b) (point n false) = (q - a • pop n (!b)) (point n false) := by
  let x := point n false
  have hn : 0 < pop n false x := pop_pos.mpr rfl
  have hz : pop n true x = 0 := by simp [x,pop,ramp,point]
  rcases le_total (p x) (q x) with h|h
  · refine ⟨true,(q x - p x) / pop n false x,div_nonneg (sub_nonneg.mpr h) hn.le,?_⟩
    change p x - _ * pop n true x = q x - _ * pop n false x
    rw [hz,mul_zero,div_mul_cancel₀ _ hn.ne']
    ring
  refine ⟨false,(p x - q x) / pop n false x,div_nonneg (sub_nonneg.mpr h) hn.le,?_⟩
  change p x - _ * pop n false x = q x - _ * pop n true x
  rw [hz,mul_zero,div_mul_cancel₀ _ hn.ne']
  ring

theorem stability (hp : Law p) (hq : Law q) :
    ∃ b, distance p (pop n b) + distance q (pop n (!b)) ≤ 24 * loss p q := by
  obtain ⟨b,a,ha,he⟩ := anchor p q
  obtain ⟨hl,hr⟩ := private_cost hp hq
  have hu := pop_law n b
  have hv := pop_law n (!b)
  obtain ⟨hi,hd⟩ := (extreme_iff hu hv).mp (pop_full n b)
  have hc : distance (p - a • pop n b) (q - a • pop n (!b)) ≤ 11 * loss p q := by
    exact (subtract hp hq hi a he).trans (by linarith)
  have hh : 2 - distance p q ≤ loss p q :=
    sub_le_sub_left (saving_distance (read n) hp hq) _
  exact ⟨b,by linarith [split hp hq hu hv hd ha,normalize hp hu a,normalize hq hv a]⟩

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
