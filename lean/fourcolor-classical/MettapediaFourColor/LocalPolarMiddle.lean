import MettapediaFourColor.LocalPolarPrefix

/-! A clean pair of rows between the two caps -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable {S : Finset (V n)} {C : Edges n}

theorem Border.blank (p : Border S C) (a : 12 ≤ n) (l : C.card ≤ 5) :
    ∃ i ≤ n, Blank S false i ∨ Blank Sᶜ false i := by
  let code (e : Sym2 (V n)) := floorAt false e / 2 - 1
  obtain ⟨k,d,e⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (C.image code).card < (Finset.range 6).card from
      lt_of_le_of_lt (Finset.card_image_le.trans l) (by simp))
  rw [Finset.mem_range] at d
  let i := 2*k
  have y : i ≤ n := by unfold i; omega
  have z : i+1 ≤ n := by unfold i; omega
  have r (j : ℕ) (u : i ≤ j) (v : j ≤ i+1) (t : T) :
      row n false j (false,t) ∈ S ↔ row n false j (true,t) ∈ S := by
    have q := v.trans z
    apply (p (rung_adj false q t)).resolve_right
    intro w
    apply e
    refine Finset.mem_image.mpr ⟨_,w,?_⟩
    unfold code
    rw [floor_pair,row_height _ q,row_height _ q]
    unfold i at *
    omega
  have f (x : Slot) : row n false (i+1) x ∈ S ↔ upstream n false (i+1) x ∈ S := by
    apply (p (wire_adj false z x)).resolve_right
    intro w
    apply e
    refine Finset.mem_image.mpr ⟨_,w,?_⟩
    unfold code
    rw [floor_pair,row_height _ z,before_height _ z]
    unfold i
    omega
  let P (t : T) := row n false i (false,t) ∈ S
  have step (t : T) : P t ↔ P (t+1) :=
    (r i le_rfl (by omega) t).trans ((f (false,t)).symm.trans
      ((r _ (by omega) le_rfl t).trans (f (true,t))))
  have allv (v : V n) (u : level false v = i+2) : v ∈ S ↔ P 0 := by
    obtain ⟨⟨b,t⟩,rfl⟩ := row_cases _ y u
    have c : P t ↔ P 0 := by
      fin_cases t
      · rfl
      · exact (step 0).symm
      exact step 2
    cases b
    · exact c
    exact (r _ le_rfl (by omega) t).symm.trans c
  refine ⟨i,y,?_⟩
  by_cases m : P 0
  · exact .inr fun v h => by simpa using (allv v h).mpr m
  exact .inl fun v h u => m ((allv v h).mp u)

theorem Border.bound (p : Border S C) {i : ℕ} (a : i ≤ n) (h : Blank S false i)
    (l : C.card ≤ 5) : S.card ≤ 5 ∧ (C.card ≤ 4 → S.card ≤ 2) ∧ (C.card ≤ 2 → S.card = 0) := by
  have f : Blank S true (n-i) := by
    intro v hv
    apply h
    simp [level] at hv ⊢
    omega
  have u : Disjoint (wires C false i) (wires C true (n-i)) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ v w =>
      simp only [wires,Finset.mem_filter,ceil_pair,floor_pair,level,Bool.false_eq_true,
        ite_false,ite_true]
      omega
  have c := Finset.card_le_card (Finset.union_subset
    (show wires C false i ⊆ C from Finset.filter_subset _ _)
    (show wires C true (n-i) ⊆ C from Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint u] at c
  have m := p.half false a h (by omega)
  have r := p.half true (Nat.sub_le n i) f (by omega)
  have upper : S ⊆ below S false i ∪ below S true (n-i) := by
    intro v x
    have j : level false v ≠ i+2 := fun y => h v y x
    simp [below,x,level] at j ⊢
    omega
  have := (Finset.card_le_card upper).trans (Finset.card_union_le _ _)
  dsimp only at m r
  omega

end
end FourColor.Augment.Local.Polar
