import Mettapedia.Combinatorics.WitnessRigidity.PrefixSmallSets

/-!
# Compressing a group of points by equal coordinate profiles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section


open Form

variable {Y : Type*} [Fintype Y] {h n t : ℕ} {S : Finset (Bits Y)}

theorem collate (S : Finset (Bits Y)) :
    ∃ r : Y → Y, (univ.image r).card ≤ 2 ^ S.card ∧
      ∀ y ∈ S, ∀ i, y i = y (r i) := by
  let f (i : Y) (y : ↥S) : Bool := y.val i
  let T := univ.image f
  have pick (x : ↥T) : ∃ i, f i = x.val := by
    obtain ⟨i,_,he⟩ := mem_image.mp x.property
    exact ⟨i,he⟩
  choose g hg using pick
  let a (i : Y) : ↥T := ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  refine ⟨g ∘ a,?_,fun y hy i => ?_⟩
  · rw [← image_image]
    exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_coe _)
      |>.trans ((card_le_univ T).trans_eq (by simp)))
  exact (congrFun (hg (a i)) ⟨y,hy⟩).symm

omit [Fintype Y] in
theorem same_test (i j : Y) : Test 9 (fun y => y i = y j) := by
  refine ⟨join (meet (atom i) (atom j)) (meet (neg (atom i)) (neg (atom j))),by simp [size],?_⟩
  intro y
  simp only [eval]
  cases y i <;> cases y j <;> decide

omit [Fintype Y] in
theorem restricted_test (T : Finset Y) (d : Bits Y) :
    Test (1 + T.card * 3) (fun y => ∀ i ∈ T, y i = d i) := by
  have h (i : Y) (_ : i ∈ T) : Test 2 (fun y => digit (y i) = digit (d i)) :=
    digit_test (atom i) (by simp [size]) _
  simpa [digit_injective.eq_iff] using all_test (P := fun i y => digit (y i) = digit (d i)) T h

def groupSize (n h : ℕ) := 1 + (1 + n * 10) + finiteSize (2^h) h

theorem group_test (hs : S.card ≤ h) :
    Test (groupSize (Fintype.card Y) h) (fun y => y ∈ S) := by
  obtain ⟨r,hr,he⟩ := collate S
  let T := univ.image r
  obtain ⟨a,ha,ea⟩ := all_test (P := fun i y => y i = y (r i)) univ
    (fun i _ => same_test i (r i))
  obtain ⟨b,hb,eb⟩ := any_test (P := fun d y => ∀ i ∈ T, y i = d i) S
    (fun d _ => restricted_test T d)
  refine ⟨meet a b,?_,fun y => ?_⟩
  · have hh := Nat.mul_le_mul hs
      (show 1 + T.card * 3 + 1 ≤ 1 + 2^h * 3 + 1 by
        have := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
        unfold T;omega)
    rw [card_univ] at ha
    rw [size]
    unfold groupSize finiteSize
    omega
  simp only [eval,Bool.and_eq_true,ea,eb,mem_univ,true_implies]
  constructor
  · rintro ⟨hy,d,hd,hh⟩
    have eq : y = d := funext (fun i =>
      (hy i).trans ((hh _ (mem_image_of_mem r (mem_univ i))).trans (he d hd i).symm))
    exact eq.symm ▸ hd
  exact fun hy => ⟨he y hy,y,hy,fun _ _ => rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
