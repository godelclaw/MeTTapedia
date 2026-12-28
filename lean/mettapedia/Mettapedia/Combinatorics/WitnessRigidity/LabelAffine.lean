import Mettapedia.Combinatorics.WitnessRigidity.LabelRequests

/-!
# Simultaneous evaluation of affine labels over finite abelian groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω L I : Type*} [AddCommGroup L]

theorem uniform [Fintype L] [Fintype Ω] [AddCommGroup Ω]
    (f : Ω → L) (hf : ∀ x y, f (x+y) = f x + f y) (hs : Function.Surjective f) (a : L) :
    Fintype.card L * (∑ w, tick (f w = a)) = Fintype.card Ω := by
  have he (b : L) : (∑ w, tick (f w = a)) = ∑ w, tick (f w = b) := by
    obtain ⟨v,hv⟩ := hs (b-a)
    apply Fintype.sum_equiv (Equiv.addRight v)
    intro w
    change tick (f w = a) = tick (f (w+v) = b)
    have h : f w + (b-a) = b ↔ f w = a := by
      rw [← add_sub_assoc,sub_eq_iff_eq_add, add_comm b a, add_left_inj]
    rw [hf,hv,h]
  calc
    _ = ∑ _ : L, ∑ w, tick (f w = a) := by simp
    _ = ∑ b : L, ∑ w, tick (f w = b) := sum_congr rfl fun b _ => he b
    _ = Fintype.card Ω := by
      rw [sum_comm]
      have h (w : Ω) : (∑ b, tick (f w = b)) = 1 := by simp [tick]
      simp [h]

abbrev Seed (I L : Type*) := L × (I → L)

variable [Fintype I]

def label (w : Seed I L) (y : Bits I) :=
  w.1 + ∑ i, if y i then w.2 i else 0

theorem label_add (w v : Seed I L) (y : Bits I) :
    label (w+v) y = label w y + label v y := by
  have he (i : I) : (if y i then (w+v).2 i else (0 : L)) =
      (if y i then w.2 i else 0) + (if y i then v.2 i else 0) := by
    cases y i <;> simp
  simp only [label,he,sum_add_distrib,Prod.fst_add]
  ac_rfl

theorem label_const (y : Bits I) (a : L) : label (a,fun _ => 0) y = a := by
  simp [label]

theorem label_single (y : Bits I) (i : I) (a b : L) :
    label (a,fun j => if j = i then b else 0) y = a + if y i then b else 0 := by
  have he (j : I) :
      (if y j then if j = i then b else 0 else 0) = if j = i then (if y i then b else 0) else 0 := by
    by_cases hj : j = i <;> simp [hj]
  simp [label,he]

theorem label_pair {y z : Bits I} (hne : y ≠ z) (a b : L) :
    ∃ w, label w y = a ∧ label w z = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases hy : y i <;> cases hz : z i <;> simp [hy,hz] at hi
  · exact ⟨(a,fun j => if j = i then b-a else 0), by rw [label_single,hy]; simp, by rw [label_single,hz]; simp⟩
  · exact ⟨(b,fun j => if j = i then a-b else 0), by rw [label_single,hy]; simp, by rw [label_single,hz]; simp⟩

variable [Fintype L]

theorem label_joint {y z : Bits I} (hne : y ≠ z) (a b : L) :
    Fintype.card L ^ 2 * (∑ w : Seed I L, tick (label w y = a) * tick (label w z = b)) =
      Fintype.card (Seed I L) := by
  have hp := uniform (fun w : Seed I L => (label w y,label w z))
    (fun u v => Prod.ext (label_add u v y) (label_add u v z))
    (by
      rintro ⟨c,d⟩
      obtain ⟨w,hy,hz⟩ := label_pair hne c d
      exact ⟨w,Prod.ext hy hz⟩) (a,b)
  simpa only [Fintype.card_prod,Prod.mk.injEq,tick_and,sq] using hp

theorem regular : Regular (label (I := I) (L := L)) (Fintype.card L - 1) := by
  have he : Fintype.card L - 1 + 1 = Fintype.card L :=
    Nat.sub_add_cancel Fintype.card_pos
  constructor
  · intro y a
    rw [he]
    exact uniform (fun w => label w y) (fun u v => label_add u v y)
      (fun b => ⟨_,label_const y b⟩) a
  · intro y z h a
    rw [he]
    exact (label_joint h a a).le

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
