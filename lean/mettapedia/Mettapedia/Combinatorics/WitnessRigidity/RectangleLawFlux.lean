import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawPotential

/-!
# The exact mass needed outside an arbitrary relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {bad : X × Y → Prop} {r c : ℝ}

theorem Cuts.cell (h : Cuts p q bad r) (hr : 0 ≤ r)
    (hp : Law p) (hq : Law q) (hc : 0 ≤ c) (a : X → ℝ) (b : Y → ℝ) :
    ∃ z, c * (bit bad z - r) - (a z.1 + b z.2) + (mean p a + mean q b) ≤ 0 := by
  let _ := inhabited hp
  let _ := inhabited hq
  let gap (z : X × Y) := a z.1 + b z.2 - c * bit bad z
  obtain ⟨z,_,hz⟩ := exists_max_image univ gap univ_nonempty
  have he (x : X) (y : Y) : (a - (fun _ : X => gap z) : X → ℝ) x + b y ≤ c * bit bad (x,y) := by
    have := hz (x,y) (mem_univ _)
    change a x + b y - c * bit bad (x,y) ≤ gap z at this
    rw [Pi.sub_apply]
    linarith
  have hh := h.potential hr hp hq hc he
  rw [mean_sub,mean_const hp] at hh
  unfold gap at hh
  exact ⟨z,by linarith⟩

/-- Finite Strassen criterion with a defect. The relation may be
directed and need not be transitive, reflexive or symmetric. -/
theorem flux_iff (hp : Law p) (hq : Law q) (hr : 0 ≤ r) :
    (∃ π, Joint p q π ∧ mean π (bit bad) ≤ r) ↔ Cuts p q bad r := by
  refine ⟨fun ⟨_,hj,hc⟩ => cuts_of_joint hj hc,?_⟩
  intro h
  let loss : Unit → X × Y → ℝ := fun _ => bit bad - fun _ => r
  have ex : ∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0 := by
    apply (joint_iff hp).mpr
    rintro g ⟨s,w,hw,_,hg⟩ a b
    have hn : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ => hw i
    obtain ⟨z,hz⟩ := h.cell hr hp hq hn a b
    refine ⟨z,?_⟩
    rw [price,← hg z]
    simpa only [loss,Pi.sub_apply,← sum_mul] using hz
  obtain ⟨π,hπ,hi⟩ := ex
  have he := hi ()
  rw [show loss () = bit bad - fun _ => r from rfl,mean_sub,mean_const (hπ.law hp)] at he
  exact ⟨π,hπ,sub_nonpos.mp he⟩

theorem support_iff (hp : Law p) (hq : Law q) :
    (∃ π, Joint p q π ∧ ∀ z, 0 < π z → ¬ bad z) ↔ Cuts p q bad 0 := by
  rw [← flux_iff hp hq le_rfl]
  exact exists_congr fun π => and_congr_right fun h => (event_zero h.nn bad).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
