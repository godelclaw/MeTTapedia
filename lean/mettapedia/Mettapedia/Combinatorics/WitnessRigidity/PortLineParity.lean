import Mettapedia.Combinatorics.WitnessRigidity.TripleSlots
import Mettapedia.Combinatorics.WitnessRigidity.PortLineRelation

/-!
# Prefix parity with exact control of a single change
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {G : I → I → Prop} {m : ℕ} {s : Slots I I m}
variable {i j : I} {x : Bits I} {d y : I → Bits A} {a : A}

def marked (y : Word m) (k : Fin (m+1)) :=
  univ.filter (fun t : Fin m => t.val < k.val ∧ y t = true)

def parity (y : Word m) (k : Fin (m+1)) :=
  decide ((marked y k).card % 2 = 1)

@[simp] theorem parity_zero (y : Word m) : parity y 0 = false := by simp [parity,marked]

theorem parity_step (y : Word m) (t : Fin m) :
    parity y t.succ = xor (parity y t.castSucc) (y t) := by
  have hn : t ∉ marked y t.castSucc := by simp [marked]
  have he : marked y t.succ =
      if y t then insert t (marked y t.castSucc) else marked y t.castSucc := by
    ext u
    by_cases h : u = t
    · subst u;cases hy : y t <;> simp [marked,hy]
    have hu : u.val ≠ t.val := Fin.val_ne_of_ne h
    cases y t <;> simp [marked,h] <;> omega
  unfold parity
  rw [he]
  cases y t
  · simp
  simp only [ite_true,card_insert_of_notMem hn,Bool.xor_true]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem flip_one {u v : Word m} {t : Fin m} (ht : u t ≠ v t)
    (hu : ∀ j, u j ≠ v j → j = t) :
    parity u (Fin.last m) ≠ parity v (Fin.last m) := by
  have he : marked u (Fin.last m) \ {t} = marked v (Fin.last m) \ {t} := by
    ext j
    by_cases h : j = t
    · simp [h]
    have hh : u j = v j := by_contra (fun hn => h (hu j hn))
    simp [marked,hh]
  have hcard (z : Word m) : (marked z (Fin.last m)).card =
      (marked z (Fin.last m) \ {t}).card + (if z t then 1 else 0) := by
    rw [sdiff_singleton_eq_erase]
    have hm : t ∈ marked z (Fin.last m) ↔ z t = true := by simp [marked]
    cases h : z t
    · rw [erase_eq_of_notMem (by simp [hm,h])]; simp
    exact (card_erase_add_one (hm.mpr h)).symm
  unfold parity
  rw [hcard u,hcard v,he]
  cases h₁ : u t <;> cases h₂ : v t <;> simp [h₁,h₂] at ht ⊢ <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
