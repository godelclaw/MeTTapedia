import MettapediaFourColor.LocalTwelveFaces

/-!
# Counting short edges at pentagons

Each pentagonal incidence either gives a short edge or sends seven
units to a face of size at least seven. At a large face charge two
units back for each consecutive pair of such receipts. The two
sending pentagons then meet on the third edge at that vertex.
-/
namespace FourColor.Augment.Local.ShortFaces
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def short (d : R.D) : Prop :=
  size R (dartOrbitFace R d) = 5 ∧ across R d ≤ 6

def send (d : R.D) : Prop :=
  size R (dartOrbitFace R d) = 5 ∧ 7 ≤ across R d

def accept (d : R.D) : Prop := send R (R.alpha d)

def consecutive (d : R.D) : Prop := accept R d ∧ accept R (R.phi d)

def tally (p : R.D → Prop) (f : OrbitFace R) := ((orbitFaceDarts R f).filter p).card

theorem toll (f : OrbitFace R) :
    7 * tally R (accept R) f ≤ 5 * size R f + 2 * tally R (consecutive R) f := by
  let s := orbitFaceDarts R f
  have rotate : tally R (accept R) f ≤
      (s.filter fun d => accept R (R.phi d)).card := by
    apply Finset.card_le_card_of_injOn R.phi.symm _ R.phi.symm.injective.injOn
    intro d h
    obtain ⟨m,u⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    rw [Equiv.apply_symm_apply]
    have z := dartOrbitFace_phi_eq R (R.phi.symm d)
    rw [Equiv.apply_symm_apply] at z
    exact ⟨(mem_orbitFaceDarts_iff R f _).mpr
      (z.symm.trans ((mem_orbitFaceDarts_iff R f d).mp m)),u⟩
  have pair : tally R (accept R) f + (s.filter fun d => accept R (R.phi d)).card ≤
      size R f + tally R (consecutive R) f := by
    unfold tally size
    simp only [s,Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    unfold consecutive
    have law (a b : Prop) : (if a then 1 else 0) + (if b then 1 else 0) ≤
        1 + @ite ℕ (a ∧ b) (Classical.propDecidable _) 1 0 := by
      by_cases h : a <;> by_cases k : b <;> simp [h,k]
    exact law _ _
  have sub : tally R (accept R) f ≤ size R f := Finset.card_filter_le _ _
  omega

theorem count_local (low : ∀ f, 5 ≤ size R f) (f : OrbitFace R) :
    210 + 7 * tally R (accept R) f ≤
      35 * size R f + 7 * tally R (send R) f +
      7 * tally R (short R) f + 2 * tally R (consecutive R) f := by
  by_cases large : 7 ≤ size R f
  · have := toll R f
    omega
  have zero : tally R (accept R) f = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d h
    obtain ⟨m,u⟩ := Finset.mem_filter.mp h
    have e := u.2
    unfold across at e
    rw [R.alpha_involutive,(mem_orbitFaceDarts_iff R f d).mp m] at e
    exact large e
  have n := low f
  by_cases pent : size R f = 5
  · have balance : tally R (send R) f + tally R (short R) f = size R f := by
      unfold tally size
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d h
      have u := (mem_orbitFaceDarts_iff R f d).mp h
      unfold send short
      rw [u,pent]
      by_cases a : 7 ≤ across R d
      · simp [a,show ¬ across R d ≤ 6 by omega]
      simp [a,show across R d ≤ 6 by omega]
    omega
  omega

end
end FourColor.Augment.Local.ShortFaces
