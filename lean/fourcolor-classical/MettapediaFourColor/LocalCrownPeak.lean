import MettapediaFourColor.LocalCrownPrice

/-!
# Every maximum cut leaves the same matching

Use the second seam to pack the twelve-face inequalities on disjoint
edges. A peak field has equality in every sheet, independently of
how its signs correlate between sheets.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} (σ : Equiv.Perm I)

private theorem cover {u v : I × X} (h : (req (graph σ) initial).Adj u v) :
    ∃ i x y, (x, y) ∈ forcedPairs ∧ s(u,v) = s(mark σ i x,mark σ i y) := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  have t := (start_table _ _).mp ⟨h.1.1,h.2⟩
  have row : ∀ a b, (a,b) ∈ forcedPairs ∨ (b,a) ∈ forcedPairs →
      ¬across a b ∧ ¬across b a ∧ (moved a ↔ moved b) := by decide +kernel
  obtain ⟨a,b,c⟩ := row x y t
  have d : jump σ x y i = j := h.1.2
  simp only [jump,a,b,↓reduceIte] at d
  change i = j at d
  subst j
  let k := if moved y then σ.symm i else i
  have f : mark σ k x = (i,x) := by by_cases w : moved y <;> simp [mark,k,c,w]
  have g : mark σ k y = (i,y) := by by_cases w : moved y <;> simp [mark,k,w]
  rcases t with t|t
  · exact ⟨k,x,y,t,by rw [f,g]⟩
  exact ⟨k,y,x,t,by rw [f,g,Sym2.eq_swap]⟩

variable [Fintype I]

private theorem upper : (edges (graph σ) initial).card ≤ Fintype.card I * 6 := by
  classical
  let E := (Finset.univ : Finset I) ×ˢ forcedPairs
  let f (z : I × X × X) := s(mark σ z.1 z.2.1,mark σ z.1 z.2.2)
  have incl : edges (graph σ) initial ⊆ E.image f := by
    rintro ⟨u,v⟩ h
    obtain ⟨i,x,y,t,e⟩ := cover σ (mem.mp h)
    exact Finset.mem_image.mpr ⟨(i,x,y),Finset.mem_product.mpr ⟨Finset.mem_univ _,t⟩,e.symm⟩
  refine (Finset.card_le_card incl).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_product,Finset.card_univ,show forcedPairs.card = 6 by decide +kernel]

private def bills (q : I × X → F2) (i : I) := hits rim.toFinset (q ∘ mark σ i)

private theorem lower (q : I × X → F2) :
    ∑ i, (bills σ q i).card ≤ (edges (graph σ) q).card := by
  let f (z : Σ _ : I, X × X) := s(mark σ z.1 z.2.1,mark σ z.1 z.2.2)
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨i,x,y⟩ h
    obtain ⟨r,b⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
    exact mem.mpr ⟨internal σ (List.mem_toFinset.mp r) i,b⟩
  · rintro ⟨i,x,y⟩ h ⟨j,a,b⟩ g k
    rcases Sym2.eq_iff.mp k with t | t
    · obtain ⟨rfl,rfl⟩ := mark_inj σ t.1
      obtain ⟨_,rfl⟩ := mark_inj σ t.2
      rfl
    have le : x < y := rim_order _ (List.mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1)
    have lt : a < b := rim_order _ (List.mem_toFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp g).2).1)
    obtain ⟨_,rfl⟩ := mark_inj σ t.1
    obtain ⟨_,rfl⟩ := mark_inj σ t.2
    exact (le.not_ge lt.le).elim

private theorem floor_cost (q : I × X → F2) :
    Fintype.card I * 6 ≤ (edges (graph σ) q).card := by
  refine le_trans ?_ (lower σ q)
  rw [← Finset.card_univ,← Finset.sum_const_nat (f := fun _ : I => 6) (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun i _ => (price (q ∘ mark σ i)).1

theorem initial_peak : Peak (graph σ) initial :=
  fun q => (upper σ).trans (floor_cost σ q)

theorem initial_size : size (req (graph σ) initial) = Fintype.card I * 6 :=
  le_antisymm (upper σ) (floor_cost σ _)

theorem unique {q : I × X → F2} (p : Peak (graph σ) q) :
    req (graph σ) q = req (graph σ) initial := by
  have cap (i : I) : (bills σ q i).card ≤ 6 := by
    by_contra! h
    have t : ∑ _ : I, 6 < ∑ j : I, (bills σ q j).card :=
      Finset.sum_lt_sum (fun j _ => (price (q ∘ mark σ j)).1) ⟨i,Finset.mem_univ _,h⟩
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at t
    exact t.not_ge ((lower σ q).trans ((p initial).trans (upper σ)))
  have incl : edges (graph σ) initial ⊆ edges (graph σ) q := by
    rintro ⟨u,v⟩ a
    have h := mem.mp a
    obtain ⟨i,x,y,b,e⟩ := cover σ h
    have d : q (mark σ i x) = q (mark σ i y) :=
      (price (q ∘ mark σ i)).2 (cap i) (x,y) b
    apply mem.mpr
    refine ⟨h.1,?_⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    · exact d.symm
  have eq := Finset.eq_of_subset_of_card_le incl (p initial)
  ext u v
  rw [← mem,← mem,eq]

end
end FourColor.Augment.Local.Crown
