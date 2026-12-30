import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesThreshold
import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadQuadratic

/-!
# The joint obstruction for covering arrays and bounded-width rewrites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open TwoFamilies

variable {W : Finset (Finset I)} [Fintype I]

theorem column_degree (W : Finset (Finset I)) (x : ↥W) :
    degree univ (column W) x = x.val.card := by
  change (columnsToRows (column W) x).card = _
  rw [restore]

theorem array_bound (h : ArrayCovers W 2) (hw : ∀ S ∈ W, S.card ≤ u)
    (ht : W.card < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    Joint (Fintype.card I) W.card u d t p l := by
  have hh : Set.InjOn (column W) (univ : Finset I) := by
    intro i _ j _ he
    by_contra hn
    obtain ⟨r,hi,hj⟩ := h.bits hn True False
    exact (hj.mp (he ▸ hi.mpr trivial)).elim
  have hg : Meeting univ (column W) := by
    intro i _ j _
    obtain ⟨S,hs,hx,_⟩ := h {i,j} ∅ (by simp) (by
      have := card_insert_le i ({j} : Finset I)
      simpa using this)
    exact ⟨⟨_,hs⟩,column_mem.mpr (hx (by simp)),column_mem.mpr (hx (by simp))⟩
  have hu : ∀ x, degree univ (column W) x ≤ u :=
    fun x => (column_degree W x).le.trans (hw _ x.property)
  simpa only [card_univ,Fintype.card_coe] using
    joint hh hg hu (by simpa using ht) hp hd l

theorem optimum_bound (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u)
    (ht : arrayMinimum I u < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    Joint (Fintype.card I) (arrayMinimum I u) u d t p l := by
  obtain ⟨W,hw,he,hc⟩ := array_min hi hu
  rw [← he] at ht ⊢
  exact array_bound hw hc ht hp hd l

theorem rewrite_bound [Fintype J] {c : ℕ} (hj : Fintype.card J = c+2)
    (hi : 2 ≤ Fintype.card I) (h : ArrayCovers W 2) (hu : 2 ≤ u)
    {D : Finset (Finset (I ⊕ I × J))} (he : Agrees (code J W) D 2)
    (hw : ∀ E ∈ D, E.card ≤ Fintype.card I + u*(c+1)+c)
    (ht : D.card < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    ∃ m ≤ D.card, Joint (Fintype.card I) m u d t p l := by
  have hm := (weighted_two_iff hj hi h hu _).mp ⟨D,he,le_rfl,hw⟩
  exact ⟨_,hm,optimum_bound hi hu (hm.trans_lt ht) hp hd l⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
