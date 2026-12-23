import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceTests
import Mathlib.Data.Finset.Powerset

/-!
# Exact survival probability on an arbitrary fixed set of pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


def Survives (s : Finset A) (z : A → W → Bool → Bool) := ∀ i ∈ s, Good (z i)

def SomeGroup (s : Finset A) (T : Table A B W) := ∃ j, Survives s (T j)

theorem survival (s : Finset A) :
    prob (Survives (W := W) s) = (1 - (3/4 : ℚ)^Fintype.card W)^s.card := by
  let P (i : A) (z : W → Bool → Bool) := i ∈ s → Good z
  have hh (i : A) : prob (P i) = if i ∈ s then 1 - (3/4 : ℚ)^Fintype.card W else 1 := by
    by_cases h : i ∈ s
    · simpa [P,h] using (pair (W := W))
    simpa [P,h] using (total (X := W → Bool → Bool))
  have hs : Survives (W := W) s = fun z => ∀ i, P i (z i) := rfl
  rw [hs,independent]
  simp only [hh,Fintype.prod_ite_mem s (fun _ => 1 - (3/4 : ℚ)^Fintype.card W),prod_const]

theorem fixed_failure (s : Finset A) :
    prob (fun T : Table A B W => ¬ SomeGroup s T) =
      (1 - (1 - (3/4 : ℚ)^Fintype.card W)^s.card)^Fintype.card B := by
  simp only [SomeGroup,not_exists]
  rw [power (fun z => ¬ Survives (W := W) s z),compl,survival]

def smallRisk (p q r k : ℕ) : ℚ :=
  p.choose k * (1 - (1 - (3/4 : ℚ)^r)^k)^q

theorem small_error {k : ℕ} (hk : k ≤ Fintype.card A) :
    prob (fun z : Table A B W => ¬ Local k z) ≤
      smallRisk (Fintype.card A) (Fintype.card B) (Fintype.card W) k := by
  let S := powersetCard k (univ : Finset A)
  let P (s : S) (z : Table A B W) := ¬ SomeGroup s.val z
  have hh (s : S) : prob (P s) =
      (1 - (1 - (3/4 : ℚ)^Fintype.card W)^k)^Fintype.card B := by
    unfold P
    rw [fixed_failure,(mem_powersetCard.mp s.property).2]
  apply le_trans (b := prob (fun z => ∃ s, P s z))
  · apply mono
    intro z h
    unfold Local at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    have hu : (univ.image v).card ≤ k := card_image_le.trans (by simp)
    obtain ⟨s,hs,hm,he⟩ := exists_subsuperset_card_eq (subset_univ _) hu (by simpa using hk)
    refine ⟨⟨s,mem_powersetCard.mpr ⟨hm,he⟩⟩,?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := hv j
    exact hi (hj _ (hs (mem_image_of_mem v (mem_univ i))))
  exact (union P).trans (by simp [hh,S,smallRisk,card_powersetCard])

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
