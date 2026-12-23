import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceTypical

/-!
# Using every available group to witness coarse feasibility
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


def risk (p q r k : ℕ) :=
  smallRisk p q r k + (p * (2 * (1/2 : ℚ)^r))^q + q * (1 - (3/4 : ℚ)^r)^p

theorem no_wide [Nonempty B] :
    prob (fun z : Table A B W => ∀ j, ¬ Wide z j) ≤
      (Fintype.card A * (2 * (1/2 : ℚ)^Fintype.card W))^Fintype.card B := by
  let P (v : A → W → Bool → Bool) := ¬ (∀ i b, ∃ w, v i w b = true)
  obtain ⟨j⟩ := ‹Nonempty B›
  have hh : prob P ≤ Fintype.card A * (2 * (1/2 : ℚ)^Fintype.card W) := by
    rw [← one P j]
    exact wide_error j
  change prob (fun z : Table A B W => ∀ j, P (z j)) ≤ _
  rw [power P B]
  apply pow_le_pow_left₀ _ hh
  unfold prob
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem amplified [Nonempty A] [Nonempty B] [Nonempty W] {k : ℕ}
    (hk : 0 < k) (hm : k ≤ Fintype.card A) :
    1 - risk (Fintype.card A) (Fintype.card B) (Fintype.card W) k ≤
      prob (fun z : Table A B W => Gap z ∧ Tests k z) := by
  let P (z : Table A B W) := ¬ Local k z
  let Q (z : Table A B W) := ∀ j, ¬ Wide z j
  have hh : prob (fun z : Table A B W => ¬ (Gap z ∧ Tests k z)) ≤
      prob (fun z => (P z ∨ Q z) ∨ Joint z) := by
    apply mono
    intro z h
    by_contra! hbad
    have hl : Local k z := not_not.mp hbad.1.1
    have hw : ¬ ∀ j, ¬ Wide z j := hbad.1.2
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    exact h ⟨⟨separate (fine_of_local hk hl) hj,hbad.2⟩,restrictions hl⟩
  have hu : prob (fun z : Table A B W => ¬ (Gap z ∧ Tests k z)) ≤
      risk (Fintype.card A) (Fintype.card B) (Fintype.card W) k := by
    apply (hh.trans (combine _ _)).trans
    exact add_le_add ((combine P Q).trans (add_le_add (small_error hm) no_wide)) joint_chance
  rw [compl] at hu
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
