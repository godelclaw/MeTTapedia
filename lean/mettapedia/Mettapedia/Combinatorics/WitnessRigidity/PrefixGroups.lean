import Mettapedia.Combinatorics.WitnessRigidity.PrefixBatch

/-!
# All sets up to the batch bound are realizable
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover Isolation SkipProgram ProbeProjection.Rows
open scoped Classical

noncomputable section


open Form

variable {Y : Type*} [Fintype Y] {h n t : ℕ} {S : Finset (Bits Y)}

def groupsSize (n h t : ℕ) := 1 + t * (groupSize n h + 1)

theorem groups_test (hs : S.card ≤ t*h) :
    Test (groupsSize (Fintype.card Y) h t) (fun y => y ∈ S) := by
  induction t generalizing S with
  | zero =>
    rw [zero_mul,nonpos_iff_eq_zero,card_eq_zero] at hs
    exact ⟨bit false,by simp [groupsSize,size],by simp [hs,eval]⟩
  | succ t ih =>
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (min_le_left S.card h)
    obtain ⟨a,ha,ea⟩ := group_test (show T.card ≤ h by omega)
    rw [Nat.succ_mul] at hs
    obtain ⟨b,hb,eb⟩ := ih (S := S \ T) (by rw [card_sdiff_of_subset ht];omega)
    refine ⟨join a b,?_,fun y => ?_⟩
    · unfold groupsSize at *
      rw [size,Nat.succ_mul];omega
    simp only [eval,Bool.or_eq_true,ea,eb,mem_sdiff]
    exact ⟨fun h => h.elim (@ht y) And.left,
      fun hy => or_iff_not_imp_left.mpr (fun hn => ⟨hy,hn⟩)⟩

theorem groups_size (h1 : 0 < h) (hh : h*2^h ≤ n) :
    groupsSize n h t ≤ 1 + t*(19*n) := by
  have hn := (Nat.le_mul_of_pos_right h (by positivity : 0 < (2:ℕ)^h)).trans hh
  unfold groupsSize groupSize finiteSize
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [mul_add,mul_add,← mul_assoc]
  omega

variable {K R : Type*} {F : K → Finset (Bits Y)}
variable {e : Tag Y ↪ Bits R} {b : ℕ}

theorem groups_realization (e : Tag Y ↪ Bits R)
    (hb : groupsSize (Fintype.card Y) h t ≤ b) (hs : S.card ≤ t*h) :
    ∃ z, dom e b z ∧ ∀ y, sat e b z y ↔ y ∈ S := by
  obtain ⟨a,ha,he⟩ := groups_test hs
  exact ⟨a.code e b,⟨a,ha.trans hb,rfl⟩,fun y => (sat_code (ha.trans hb) e y).trans (he y)⟩

theorem groups_valid (hf : Valid (sat e b) F)
    (hb : groupsSize (Fintype.card Y) h t ≤ b) : IsolatesSmall F (t*h) := by
  apply hf.small
  intro S hs
  obtain ⟨z,_,he⟩ := groups_realization e hb hs
  exact ⟨z,he⟩

theorem groups_selector {Q : Type} {M : Machine (Address b R) Q}
    {out : Q → K} {r : ℕ}
    (hf : Replication.Solves M out (dom e b) (sat e b) F r)
    (hb : groupsSize (Fintype.card Y) h t ≤ b) : IsolatesSmall F (t*h) := by
  intro S hs hh
  obtain ⟨z,hz,he⟩ := groups_realization e hb hh
  obtain ⟨y,hy⟩ := hs
  obtain ⟨_,u,_,hk,_⟩ := hf z hz ⟨y,(he _).mpr hy⟩
  rw [show sat e b z = (fun z => z ∈ S) by ext;exact he _] at hk
  exact ⟨out u,success_card.mp hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
