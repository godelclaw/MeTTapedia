import Mettapedia.Combinatorics.WitnessRigidity.JointTestHelly
import Mettapedia.Combinatorics.WitnessRigidity.JointTestConditional
import Mettapedia.Combinatorics.WitnessRigidity.JointTestSupport

/-!
# Conditional observations with a common coupling
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {D : I → Demand (X × Y)}

def bound (p : X → ℝ) (q : Y → ℝ) :=
  (Fintype.card (Live p) - 1) * (Fintype.card (Live q) - 1) + 1

/-- Count actual atoms. The costs ignore all pairs outside the two supports. -/
def Refutation (p : X → ℝ) (q : Y → ℝ) (D : I → Demand (X × Y)) : Prop :=
  ∃ s : Finset I, s.card ≤ bound p q ∧
    ∃ g, Mix (fun i : s => trim p q (D i.val).loss) g ∧
      ∃ a b, ∀ x y, a x + b y - (mean (reduced p) a + mean (reduced q) b) < g (x,y)

theorem conditional_iff (hp : Law p) (hq : Law q) :
    (∃ π, Joint p q π ∧ ∀ i, (D i).Holds π) ↔
      ∃ ρ, Joint (reduced p) (reduced q) ρ ∧
        ∀ i, mean ρ (trim p q (D i).loss) ≤ 0 := by
  rw [← trim_iff hp hq (fun i => (D i).loss)]
  exact exists_congr fun π => and_congr_right fun hπ =>
    forall_congr' fun i => ((D i).loss_iff hπ.nn).symm

theorem impossible_iff (hp : Law p) (hq : Law q) :
    (¬ ∃ π, Joint p q π ∧ ∀ i, (D i).Holds π) ↔ Refutation p q D := by
  rw [conditional_iff hp hq]
  constructor
  · exact small_certificate (loss := fun i => trim p q (D i).loss)
      hp.reduced_law hq.reduced_law
  · rintro ⟨s,_,hg⟩ ⟨ρ,hρ,hi⟩
    exact (certificate_iff (loss := fun i : s => trim p q (D i.val).loss)
      (q := reduced q) hp.reduced_law).mpr hg ⟨ρ,hρ,fun i => hi i.val⟩

theorem assemble (hp : Law p) (hq : Law q)
    (h : ∀ s : Finset I, s.card ≤ bound p q →
      ∃ π, Joint p q π ∧ ∀ i ∈ s, (D i).Holds π) :
    ∃ π, Joint p q π ∧ ∀ i, (D i).Holds π := by
  by_contra hf
  obtain ⟨s,hs,hg⟩ := (impossible_iff hp hq).mp hf
  obtain ⟨π,hπ,hi⟩ := h s hs
  obtain ⟨ρ,hρ,hr⟩ := (conditional_iff (D := fun i : s => D i.val) hp hq).mp
    ⟨π,hπ,fun i => hi i.val i.property⟩
  exact (certificate_iff (loss := fun i : s => trim p q (D i.val).loss)
    (q := reduced q) hp.reduced_law).mpr hg ⟨ρ,hρ,hr⟩

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
