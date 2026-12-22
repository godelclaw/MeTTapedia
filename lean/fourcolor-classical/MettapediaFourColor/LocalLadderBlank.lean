import MettapediaFourColor.LocalLadderPrefix

/-! Five crossing edges must miss a complete belt of two consecutive rows. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

variable {S : Finset (V k)} {C : Edges k}

theorem circular {P : I k → Prop} (d : ∀ j, P j ↔ P (next j)) (j : I k) :
    P j ↔ P (ray false (first k)) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have e : next i.castSucc = i.succ := by
      apply Fin.ext
      have sz : i.val + 1 < 2*m k := i.succ.isLt
      simp only [next,Fin.val_castSucc,Fin.val_succ]
      split <;> omega
    rw [← e,← d]
    exact ih

theorem Border.blank (p : Border S C) (l : C.card ≤ 5) :
    ∃ i ≤ h k, Blank S false i ∨ Blank Sᶜ false i := by
  let code (e : Sym2 (V k)) := (floorAt false e - 1) / 2
  obtain ⟨z,d,e⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (C.image code).card < (Finset.range 6).card from
      lt_of_le_of_lt (Finset.card_image_le.trans l) (by simp))
  rw [Finset.mem_range] at d
  let i := 2*z
  have y : i ≤ h k := by unfold i h; omega
  have u : i+1 ≤ h k := by unfold i h; omega
  have r (j : ℕ) (v : i ≤ j) (w : j ≤ i+1) (t : I k) :
      row k false j t ∈ S ↔ row k false j (mate j t) ∈ S := by
    have q := w.trans u
    apply (p (rung_adj false q t)).resolve_right
    intro g
    apply e
    refine Finset.mem_image.mpr ⟨_,g,?_⟩
    unfold code
    rw [floor_pair,row_height _ q,row_height _ q]
    unfold i at *
    omega
  have f (x : I k) : row k false i x ∈ S ↔ row k false (i+1) x ∈ S := by
    symm
    apply (p (wire_adj false u x)).resolve_right
    intro w
    apply e
    refine Finset.mem_image.mpr ⟨_,w,?_⟩
    unfold code
    rw [floor_pair,row_height _ u,before_height _ u]
    unfold i
    omega
  let P (t : I k) := row k false i t ∈ S
  have s (t : I k) : P t ↔ P (next t) := by
    by_cases a : east i t
    · simpa only [P,mate,ite_eq_left a] using r i le_rfl (by omega) t
    have b : east (i+1) t := by unfold east at *; omega
    have g := r (i+1) (by omega) le_rfl t
    rw [mate,ite_eq_left b] at g
    exact (f t).trans (g.trans (f _).symm)
  have allv (v : V k) (t : level false v = i+1) : v ∈ S ↔ P (ray false (first k)) := by
    obtain ⟨j,rfl⟩ := row_cases _ y t
    exact circular s j
  refine ⟨i,y,?_⟩
  by_cases m : P (ray false (first k))
  · exact .inr fun v h => by simpa using (allv v h).mpr m
  exact .inl fun v h u => m ((allv v h).mp u)

theorem Border.bound (p : Border S C) {i : ℕ} (a : i ≤ h k) (q : Blank S false i)
    (l : C.card ≤ 5) : S.card ≤ 5 ∧ (C.card ≤ 4 → S.card ≤ 2) ∧ (C.card ≤ 2 → S.card = 0) := by
  have f : Blank S true (h k - i) := by
    intro v hv
    have e : level false v + level true v = _ := length_sum v false
    exact q _ (by omega)
  have u : Disjoint (wires C false i) (wires C true (h k - i)) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ v w =>
      have x : level false v + level true v = _ := length_sum v false
      have y : level false w + level true w = _ := length_sum w false
      simp only [wires,Finset.mem_filter,ceil_pair,floor_pair]
      omega
  have c := Finset.card_le_card (Finset.union_subset
    (show wires C false i ⊆ C from Finset.filter_subset _ _)
    (show wires C true (h k - i) ⊆ C from Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint u] at c
  have m := p.half false a q (by omega)
  have r := p.half true (Nat.sub_le (h k) i) f (by omega)
  have upper : S ⊆ below S false i ∪ below S true (h k - i) := by
    intro v x
    have e : level false v + level true v = _ := length_sum v false
    have j : level false v ≠ i+1 := fun y => q v y x
    simp only [Finset.mem_union,below,Finset.mem_filter,x,true_and]
    omega
  have := (Finset.card_le_card upper).trans (Finset.card_union_le _ _)
  dsimp only at m r
  omega

end
end FourColor.Augment.Local.Ladder
