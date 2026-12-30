import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeSupport

/-!
# Sites accessible before the last allowed positive answer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


def base (t D : ℕ) := ∑ j ∈ range t, D.choose (j+1)

def Pool (F : QueryTree I Bool Bool d) (k : ℕ) (R : Finset I) :=
  ∀ A : Finset I, A.card ≤ k → path F A ⊆ R

structure Core (F : QueryTree I Bool Bool d) (t D : ℕ) (R : Finset I) : Prop where
  size : R.card ≤ base t D
  early : ∀ A : Finset I, A.card < t → path F A ⊆ R

theorem Adaptive.core (h : Adaptive H t D F) : ∃ R, Core F t D R := by
  cases t with
  | zero => exact ⟨∅,by simp,fun _ ha => by omega⟩
  | succ k =>
    obtain ⟨R,_,hg⟩ := inventory F k D (Subset.refl (∅ : Finset I))
    refine ⟨R,hg.size,fun A ha => ?_⟩
    have hh := hg.cover A (by simp) (Nat.le_of_lt_succ ha)
    simp only [empty_union,sdiff_empty] at hh
    exact hh (h.cost A ha.le)

theorem Adaptive.support (h : Adaptive H t D F) :
    ∃ R, Pool F t R ∧ R.card ≤ mass D t := by
  obtain ⟨R,_,hg⟩ := inventory F t D (Subset.refl (∅ : Finset I))
  refine ⟨R,fun A ha => ?_,hg.size⟩
  have hh := hg.cover A (by simp) ha
  simp only [empty_union,sdiff_empty] at hh
  exact hh (h.cost A ha)

theorem Pool.hits (h : Correct H t F) (hr : Pool F k R) (hk : k ≤ t) :
    Hits H (t+1+k) R := by
  intro E he
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (min_le_right k (E ∩ R).card)
  have hh : E ∩ zeros F A ⊆ (E ∩ R) \ A := by
    intro i hi
    obtain ⟨hi,hz⟩ := mem_inter.mp hi
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,hr A (by omega) hq⟩,hn⟩
  have ht := (h.hits (show A.card ≤ t by omega) E he).trans (card_le_card hh)
  rw [card_sdiff_of_subset ha] at ht
  omega

theorem Adaptive.fixed (h : Adaptive H t D F) :
    ∃ R, Separates H t R ∧ R.card ≤ mass D t := by
  obtain ⟨R,hr,hc⟩ := h.support
  exact ⟨R,fixed_iff.mpr (by rw [show 2*t+1=t+1+t by omega]; exact hr.hits h.toCorrect le_rfl),hc⟩

theorem Adaptive.usable (h : Adaptive H t D F) (he : E ∈ H) : 2*t+1 ≤ E.card := by
  obtain ⟨R,hr,_⟩ := h.fixed
  exact (fixed_iff.mp hr E he).trans (card_le_card inter_subset_left)

theorem Core.hits (h : Correct H t F) (hr : Core F t D R) : Hits H (2*t) R := by
  cases t with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ t =>
    have hh : Pool F t R := fun A ha => hr.early A (Nat.lt_succ_of_le ha)
    rw [show 2*(t+1) = t+1+1+t by omega]
    exact hh.hits h (Nat.le_succ _)

theorem Core.reached (h : Correct H t F) (hr : Core F t D R)
    (he : E ∈ H) (hc : (E ∩ R).card = 2*t) (ha : A ⊆ E ∩ R) (ht : A.card = t) :
    A ⊆ path F A := by
  by_contra hn
  let B := A ∩ path F A
  have hb : B ⊂ A := ssubset_iff_of_subset inter_subset_left |>.mpr
    (by obtain ⟨i,hi,hh⟩ := not_subset.mp hn
        exact ⟨i,hi,fun hh' => hh (mem_inter.mp hh').2⟩)
  have hp : path F A = path F B := replay fun i hi => by simp [B,hi]
  have hs : path F A ⊆ R := hp.symm ▸ hr.early B ((card_lt_card hb).trans_eq ht)
  have hh : E ∩ zeros F A ⊆ (E ∩ R) \ A := by
    intro i hi
    obtain ⟨hi,hz⟩ := mem_inter.mp hi
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,hs hq⟩,hn⟩
  have hm := (h.hits ht.le E he).trans (card_le_card hh)
  rw [card_sdiff_of_subset ha] at hm
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
