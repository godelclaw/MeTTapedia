import MettapediaFourColor.LocalPortFiveSubfamily

/-!
# Changes on a cyclic word

Suppose no two consecutive sites are marked and the flanks of each
mark have equal colours. Fill each mark with that common colour.
Each mark suppresses two changes. Every colour present in a nonconstant
cyclic word contributes at least one change, on leaving that colour.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {n : ℕ} [NeZero n]

theorem leave (w : Fin n → Ink) (i j : Fin n) (diff : w i ≠ w j) :
    ∃ k, w k = w i ∧ w k ≠ w (k+1) := by
  by_contra! h
  have keep (l : ℕ) : w (i + (l : Fin n)) = w i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ,← add_assoc,← h _ ih,ih]
  exact diff (by simpa using (keep (j-i).val).symm)

theorem changes (w : Fin n → Ink) (a : Ink) (rich : ∀ c, c ≠ a → ∃ i, w i = c) :
    3 ≤ (Finset.univ.filter fun i => w i ≠ w (i+1)).card := by
  let colors := (Finset.univ : Finset Ink).erase a
  let ends := Finset.univ.filter fun i => w i ≠ w (i+1)
  have size : colors.card = 3 := by
    unfold colors
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide +kernel
  have sub : colors ⊆ ends.image w := by
    intro c hc
    have nc := (Finset.mem_erase.mp hc).1
    obtain ⟨i,rfl⟩ := rich c nc
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (colors.erase (w i)).card by
      rw [Finset.card_erase_of_mem hc,size]; decide)
    obtain ⟨g,bm⟩ := Finset.mem_erase.mp hb
    obtain ⟨j,rfl⟩ := rich b (Finset.mem_erase.mp bm).1
    obtain ⟨k,e,d⟩ := leave w i j g.symm
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,e⟩
  rw [← size]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem places (w : Fin n → Ink) (s : Finset (Fin n)) (a : Ink)
    (apart : ∀ i ∈ s, i + 1 ∉ s) (tie : ∀ i, i + 1 ∈ s → w i = w (i + 1 + 1))
    (rich : ∀ c, c ≠ a → ∃ i, i ∉ s ∧ w i = c) :
    2 * s.card + 3 ≤ n := by
  let u := fun i => if i ∈ s then w (i+1) else w i
  have many := changes u a (by
    intro c ne
    obtain ⟨i,out,e⟩ := rich c ne
    exact ⟨i,(ite_eq_right out).trans e⟩)
  let ends := Finset.univ.filter fun i => u i ≠ u (i+1)
  let before := s.image (fun i => i-1)
  have size : before.card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have member (i) : i ∈ before ↔ i+1 ∈ s := by
    simp only [before,Finset.mem_image,sub_eq_iff_eq_add]
    simp
  have sep : Disjoint s before := Finset.disjoint_left.mpr
    fun i hi k => apart i hi ((member i).mp k)
  have ok : Disjoint (s ∪ before) ends := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    apply (Finset.mem_filter.mp he).2
    rcases Finset.mem_union.mp hi with m|m
    · simp [u,m,apart _ m]
    have k := (member i).mp m
    have off : i ∉ s := fun t => apart i t k
    simp only [u,ite_eq_right off,ite_eq_left k,tie i k]
  have count := Finset.card_le_univ (s ∪ before ∪ ends)
  rw [Finset.card_union_of_disjoint ok,Finset.card_union_of_disjoint sep,size,
    Fintype.card_fin] at count
  change 3 ≤ ends.card at many
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
