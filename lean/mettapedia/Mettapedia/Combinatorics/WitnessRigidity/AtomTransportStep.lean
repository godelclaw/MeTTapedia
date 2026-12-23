import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportVariation

/-!
# How the three errors control growth of a signed difference
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


theorem compare_two (a b c : ℝ) :
    |a| + |b| ≤ 2 * |c| + (|a+c| + |b+c|) := by
  have hh (x : ℝ) : |x| ≤ |x+c| + |c| := by
    simpa using abs_sub (x+c) c
  linarith [hh a,hh b]

theorem grow_two (a b c d : ℝ) :
    2 * |c| ≤ |d| + (|a+c| + |b+c|) + |a+b+d| := by
  have he : c+c = d + (a+c+(b+c)) - (a+b+d) := by ring
  calc
    _ = |c+c| := by rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by
      rw [he]
      exact (abs_sub _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)

variable {n : ℕ}

def tip (p q : World n → ℝ) (l : Level n) :=
  |change p q l true 2| + |change p q l false 2|

def noise (p q : World n → ℝ) (l : Level n) :=
  (∑ x, shiftErr p q 1 l x) + (∑ x, shiftErr p q 2 l x)

theorem noise_nn (p q : World n → ℝ) (l) : 0 ≤ noise p q l :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem extraction (p q : World n → ℝ) (l : Level n) :
    (|change p q l false 0 + change p q l true 2| +
      |change p q l false 1 + change p q l true 2|) +
    (|change p q l true 0 + change p q l false 2| +
      |change p q l true 1 + change p q l false 2|) ≤ noise p q l := by
  rw [noise,Fin.sum_univ_three,Fin.sum_univ_three]
  unfold shiftErr
  rw [show (0:Fin 3)-1=2 by decide,show (1:Fin 3)-1=0 by decide,
    show (2:Fin 3)-1=1 by decide,show (0:Fin 3)-2=1 by decide,
    show (1:Fin 3)-2=2 by decide,show (2:Fin 3)-2=0 by decide,
    add_comm (change p q l true 0),add_comm (change p q l true 1)]
  linarith [abs_nonneg (change p q l false 0 + change p q l true 1),
    abs_nonneg (change p q l false 1 + change p q l true 0)]

theorem growth (p q : World n → ℝ) (i : Fin n) :
    2 * tip p q i.castSucc ≤ tip p q i.succ + noise p q i.castSucc +
      ∑ b, linkErr p q i b := by
  let d := change p q
  let l := i.castSucc
  simp only [Fintype.sum_bool,linkErr,Bool.not_false,Bool.not_true,tip]
  linarith [grow_two (d l false 0) (d l false 1) (d l true 2) (d i.succ true 2),
    grow_two (d l true 0) (d l true 1) (d l false 2) (d i.succ false 2),extraction p q l]

theorem layer (p q : World n → ℝ) (l : Level n) :
    (∑ b, ∑ x, |change p q l b x|) ≤ 3 * tip p q l + noise p q l := by
  let d := change p q
  simp only [Fintype.sum_bool,Fin.sum_univ_three,tip]
  linarith [compare_two (d l false 0) (d l false 1) (d l true 2),
    compare_two (d l true 0) (d l true 1) (d l false 2),extraction p q l]

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
