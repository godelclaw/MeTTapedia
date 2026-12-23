import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceSupport
import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceSquare

/-!
# Finite probability bounds on the smallest joint failure certificate
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [Nonempty W]


def Window (k h : ℕ) (T : Table A B W) :=
  Gap T ∧ Tests k T ∧
  (∀ g, Counter (two 1) (two 2) (accept T) g → k < (support g).card) ∧
  ∃ g, Counter (two 1) (two 2) (accept T) g ∧ (support g).card ≤ h

theorem window (s : Finset A) (l : ℕ) {k : ℕ} (hk : k ≤ Fintype.card A) :
    1 - (error (Fintype.card A) (Fintype.card B) (Fintype.card W) +
      smallRisk (Fintype.card A) (Fintype.card B) (Fintype.card W) k +
      (Fintype.card B * (1 - (3/4 : ℚ)^Fintype.card W)^s.card) / (l+1 : ℚ)) ≤
      prob (Window (A := A) (B := B) (W := W) k (s.card+l)) := by
  let P (z : Table A B W) := ¬ Gap z
  let Q (z : Table A B W) := ¬ Local k z
  let U (z : Table A B W) := l < (remaining s z).card
  have hh : prob (fun z : Table A B W => ¬ Window k (s.card+l) z) ≤
      prob (fun z => (P z ∨ Q z) ∨ U z) := by
    apply mono
    intro z h
    by_contra! hbad
    have hg : Gap z := not_not.mp hbad.1.1
    have ht := restrictions (k := k) (T := z) (not_not.mp hbad.1.2)
    exact h ⟨hg,ht,fun g hg' => many_pairs (g := g) ht hg',
      upper_support (s := s) (mt together.mpr hg.2) (le_of_not_gt hbad.2)⟩
  have hp : prob P ≤ error (Fintype.card A) (Fintype.card B) (Fintype.card W) := by
    unfold P
    rw [compl]
    linarith [general (A := A) (B := B) (W := W)]
  have hq : prob Q ≤ smallRisk (Fintype.card A) (Fintype.card B) (Fintype.card W) k :=
    small_error hk
  have hu := (hh.trans (combine _ _)).trans
    (add_le_add ((combine P Q).trans (add_le_add hp hq)) (tail (B := B) (W := W) s l))
  rw [compl] at hu
  linarith

theorem local_gap (k : ℕ) :
    1 - (error (Fintype.card A) (Fintype.card B) (Fintype.card W) +
      (Fintype.card A : ℚ)^k * (k * (3/4 : ℚ)^Fintype.card W)^Fintype.card B) ≤
      prob (fun T : Table A B W => Gap T ∧ Tests k T) := by
  have h : prob (fun T : Table A B W => ¬ (Gap T ∧ Tests k T)) ≤
      prob (fun T : Table A B W => ¬ Gap T ∨ ¬ Local k T) := by
    apply mono
    intro z hz
    by_contra! hh
    exact hz ⟨hh.1,restrictions hh.2⟩
  have hh := (h.trans (combine _ _)).trans (add_le_add le_rfl (local_error k))
  rw [compl,compl] at hh
  linarith [general (A := A) (B := B) (W := W)]

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
