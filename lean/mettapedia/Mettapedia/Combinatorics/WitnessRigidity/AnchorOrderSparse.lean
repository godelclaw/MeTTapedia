import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderExposed

/-!
# An opposite pair with at most one common vertex of divergence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable [Fintype X]

theorem reduce (B : X × X → Prop) (v : Cycle R → ℝ)
    (hne : ∀ C, (∀ e ∈ support C, B e) → v C ≠ 0)
    (ex : ∃ C D, Opposes v C D ∧ (∀ e ∈ support C, B e) ∧ (∀ e ∈ support D, B e)) :
    ∃ C D, Opposes v C D ∧ (∀ e ∈ support C, B e) ∧ (∀ e ∈ support D, B e) ∧
      (branches C D).card ≤ 1 := by
  let _ := cycles_finite R
  let _ := Fintype.ofFinite (Cycle R)
  let A (C : Cycle R) := ∀ e ∈ support C, B e
  let S := univ.filter (fun t : Cycle R × Cycle R => Opposes v t.1 t.2 ∧ A t.1 ∧ A t.2)
  obtain ⟨C,D,h⟩ := ex
  have hn : (C,D) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨U,V⟩,hu,low⟩ := exists_min_image S
    (fun t => (support t.1 ∪ support t.2).card) ⟨_,hn⟩
  obtain ⟨ho,hU,hV⟩ := (mem_filter.mp hu).2
  refine ⟨U,V,ho,hU,hV,?_⟩
  by_contra! h
  obtain ⟨x,y,hx,hy,he⟩ := one_lt_card_iff.mp h
  obtain ⟨E,hs,h1,h2⟩ := policy hx hy he
  have hh : A E := by
    intro e he
    rcases mem_union.mp (hs he) with h|h
    · exact hU _ h
    exact hV _ h
  rcases lt_or_gt_of_ne (hne _ hh) with h|h
  · have hm : (U,E) ∈ S := mem_filter.mpr ⟨mem_univ _,⟨ho.1,h⟩,hU,hh⟩
    exact (card_lt_card h1).not_ge (low (U,E) hm)
  have hm : (E,V) ∈ S := mem_filter.mpr ⟨mem_univ _,⟨h,ho.2⟩,hh,hV⟩
  exact (card_lt_card h2).not_ge (low (E,V) hm)

theorem sparse (hc : Normal c) (hs : Single (totals R c) (totals R p))
    (hf : ¬ Certified (totals R c) (totals R p)) :
    ∃ C D : Cycle R, Opposes (totals R c) C D ∧
      0 < charge (totals R c) (totals R p) C D ∧ (branches C D).card ≤ 1 := by
  let _ := cycles_finite R
  obtain ⟨t,z,hz,hb,U,V,ho,hU,hV⟩ := face size_pos hs hf
  obtain ⟨B,hB⟩ := exposed hc hb
  have hn (C : Cycle R) (h : ∀ e ∈ support C, B e) : totals R c C ≠ 0 := by
    intro he
    have hu := hs _ he.le
    have hv := (hB C).mpr h
    unfold Hits at hv
    rw [he,mul_zero,zero_add] at hv
    exact hu.not_gt (hv.symm ▸ mul_pos hz (size_pos C))
  obtain ⟨C,D,he,hC,hD,hk⟩ := reduce B _ hn ⟨U,V,ho,(hB _).mp hU,(hB _).mp hV⟩
  exact ⟨C,D,he,win he size_pos hz ((hB _).mpr hC) ((hB _).mpr hD),hk⟩

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
