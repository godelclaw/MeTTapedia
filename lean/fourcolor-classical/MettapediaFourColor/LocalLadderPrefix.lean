import MettapediaFourColor.LocalLadderInitial

/-! A cut budget from either ladder to an empty row. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

variable {S : Finset (V k)} {C : Edges k}

theorem Bound.shorten {t c a d : ℕ} {w : Stripe k} (h : Bound t c a w) (l : d ≤ a) :
    Bound t c d w := by unfold Bound at *; omega

theorem Border.budget (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ h k) : Budget S C b i := by
  induction i with
  | zero => exact p.begin_budget b
  | succ i ih =>
    obtain ⟨c,u,v⟩ := ih (by omega)
    have y : i ≤ h k := by omega
    let z := stripe S b i
    refine ⟨c + (changes (incoming S b i) z).card + (solo i z).card,?_,?_⟩
    · exact le_trans (Nat.add_le_add ((Nat.add_le_add u le_rfl).trans
        (p.in_count b y)) le_rfl) (p.rung_count b y)
    rw [shift]
    apply (v.step z).shorten
    have d : below S b (i+1) ⊆ below S b i ∪ z.image (row k b i) := by
      intro x w
      obtain ⟨e,f⟩ := Finset.mem_filter.mp w
      by_cases j : level b x ≤ i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,j⟩)
      obtain ⟨idx,rfl⟩ := row_cases b y (v := x) (by omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx,by simp [z,stripe,e],rfl⟩)
    exact (Finset.card_le_card d).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add le_rfl Finset.card_image_le))

def Blank (S : Finset (V k)) (b : Bool) (i : ℕ) := ∀ v, level b v = i+1 → v ∉ S

theorem Border.half (p : Border S C) (b : Bool) {i : ℕ} (a : i ≤ h k)
    (u : Blank S b i) (l : (wires C b i).card ≤ 5) :
    let m := (below S b i).card
    let d := (wires C b i).card
    m ≤ 5 ∧ (d ≤ 4 → m ≤ 2) ∧ (d ≤ 2 → m = 0) := by
  obtain ⟨c,t,e⟩ := p.budget b a
  have z : stripe S b i = ∅ := by
    ext x; simp [stripe,u _ (row_height b a x)]
  have v := p.in_count b a
  rw [z] at v
  simp only [changes,Finset.sdiff_empty,Finset.empty_sdiff,Finset.union_empty] at v
  unfold Bound at e
  dsimp only
  omega

end
end FourColor.Augment.Local.Ladder
