import Mettapedia.Combinatorics.WitnessRigidity.ReplicationTransfer
import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerHosts

/-!
# Pullback of additive observations along signed bit projections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner
open scoped Classical

noncomputable section

variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V]
variable {p : Wiring I J} {v : J → V} {s : V} {x : Bits I} {h : ℕ}

def coeff (p : Wiring I J) (v : J → V) (i : I) :=
  ∑ j, if p.tap j = some i then (if p.mask j then -(v j) else v j) else 0

def offset (p : Wiring I J) (v : J → V) := tally v univ p.mask

omit [Fintype J] in
theorem one (p : Wiring I J) (x : Bits I) (v : J → V) (j : J) :
    (if p.bit x j then v j else 0) = (if p.mask j then v j else 0) +
      ∑ i, if x i then
        (if p.tap j = some i then (if p.mask j then -(v j) else v j) else 0) else 0 := by
  cases h : p.tap j with
  | none => simp [Wiring.bit,h]
  | some i =>
    rw [sum_eq_single i]
    · cases h₁ : x i <;> cases h₂ : p.mask j <;> simp [Wiring.bit,h,h₁,h₂]
    · intro k _ hne
      simp [Ne.symm hne]
    · simp

theorem observation (p : Wiring I J) (x : Bits I) (v : J → V) :
    tally v univ (p.bit x) = offset p v + tally (coeff p v) univ x := by
  unfold offset tally
  simp_rw [one p x v]
  rw [sum_add_distrib,sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
  congr 1
  apply sum_congr rfl
  intro i _
  cases he : x i <;> simp [coeff]

theorem pull_iff :
    cell v s (p.bit x) ↔ cell (coeff p v) (s - offset p v) x := by
  change tally v univ (p.bit x) = s ↔ tally (coeff p v) univ x = _
  rw [observation,add_comm,eq_sub_iff_add_eq]

theorem image_le (p : Wiring I J) (v : J → V) :
    (forms (coeff p v) univ).card ≤ (forms v univ).card := by
  have he : forms (coeff p v) univ ⊆ (forms v univ).image (fun b => b - offset p v) := by
    intro b hb
    obtain ⟨x,rfl⟩ := mem_forms.mp hb
    refine mem_image.mpr ⟨_,mem_forms.mpr ⟨p.bit x,rfl⟩,?_⟩
    rw [observation,add_sub_cancel_left]
  exact (card_le_card he).trans card_image_le

omit [Fintype I] in
theorem binary (p : Wiring I J) (hv : Binary v) : Binary (coeff p v) := by
  intro i
  rw [coeff,← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  by_cases he : p.tap j = some i
  · cases p.mask j <;> simp only [he,ite_true,Bool.false_eq_true,ite_false,hv j]
    rw [← neg_add,hv j,neg_zero]
  simp [he]

theorem light (p : Wiring I J) (hv : Light v h) : Light (coeff p v) h := by
  rcases hv with hi | ⟨hb,hi⟩
  · exact .inl ((image_le p v).trans hi)
  exact .inr ⟨binary p hb,(image_le p v).trans hi⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
