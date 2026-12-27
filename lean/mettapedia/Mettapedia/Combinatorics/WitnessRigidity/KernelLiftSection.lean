import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftCalibrate

/-!
# Mixed-sign tests for a fixed refinement of the observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}
variable {α : X → I} {β : Y → J} {g : I × J → ℝ}

theorem split_slice (hp : Law p) {π : X × Y → ℝ} :
    Slice marginals (Sum.elim p q) π ↔ Joint p q π := by
  constructor
  · intro h
    refine ⟨h.1.nn,fun x => ?_,fun y => ?_⟩
    · rw [← rows,h.2]
      rfl
    · rw [← cols,h.2]
      rfl
  · intro h
    refine ⟨h.law hp,?_⟩
    rintro (x|y)
    · exact (rows π x).trans (h.row x)
    · exact (cols π y).trans (h.col y)

theorem Split.marginal (ha : Split p α P r) : Law p :=
  ha.restore ▸ push_law ha.law ha.localLaw

def correction (α : X → I) (β : Y → J) (K : I × J → X × Y → ℝ) (f : X × Y → ℝ) :=
  pull (record α β) (pull K f)

def Keeps (p : X → ℝ) (q : Y → ℝ) (α : X → I) (β : Y → J)
    (K : I × J → X × Y → ℝ) (f : X × Y → ℝ) :=
  ∀ ⦃π⦄, Joint p q π → mean π f ≤ 0 → mean (roundTrip α β K π) f ≤ 0

def Straddles (P : I → ℝ) (Q : J → ℝ) (g : I × J → ℝ) :=
  (∃ w, Joint P Q w ∧ 0 < mean w g) ∧ (∃ w, Joint P Q w ∧ mean w g < 0)

def InteriorPoint (P : I → ℝ) (Q : J → ℝ) (K : I × J → X × Y → ℝ) :=
  ∃ w, Joint P Q w ∧ Full (push K w)

theorem correct (π : X × Y → ℝ) :
    mean π (correction α β K f) = mean (roundTrip α β K π) f := by
  rw [roundTrip,integrate,integrate,correction]

theorem keeps_iff (hp : Law p) :
    Keeps p q α β K f ↔ Accepts marginals (Sum.elim p q) f (correction α β K f) := by
  simp only [Accepts,Keeps,split_slice hp,correct]

theorem recovered (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K) (w : I × J → ℝ) :
    mean (push K w) (correction α β K f) = mean (push K w) f := by
  rw [correct,roundTrip,section_law ha hb hk]

theorem straddles (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hm : Straddles P Q (pull K f)) :
    Calibrated marginals (Sum.elim p q) f (correction α β K f) := by
  obtain ⟨⟨w,hw,h₁⟩,⟨v,hv,h₂⟩⟩ := hm
  exact ⟨⟨_,(split_slice ha.marginal).mpr (fine ha hb hk hw),recovered ha hb hk w,
      by rwa [integrate]⟩,
    ⟨_,(split_slice ha.marginal).mpr (fine ha hb hk hv),recovered ha hb hk v,
      by rwa [integrate]⟩⟩

theorem weak (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hm : Straddles P Q (pull K f)) :
    Keeps p q α β K f ↔
    ∀ ⦃π⦄, Joint p q π → mean (roundTrip α β K π) f ≤ mean π f := by
  rw [keeps_iff ha.marginal,calibrated (straddles ha hb hk hm)]
  simp only [split_slice ha.marginal,correct]

theorem strong (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hm : Straddles P Q (pull K f)) (hi : InteriorPoint P Q K) :
    Keeps p q α β K f ↔
    ∀ ⦃π⦄, Joint p q π → mean (roundTrip α β K π) f = mean π f := by
  obtain ⟨w,hw,hh⟩ := hi
  rw [keeps_iff ha.marginal,contact (straddles ha hb hk hm)
    ⟨_,(split_slice ha.marginal).mpr (fine ha hb hk hw),hh,recovered ha hb hk w⟩]
  simp only [split_slice ha.marginal,correct]

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
