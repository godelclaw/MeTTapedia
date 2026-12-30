import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthTriangle

/-!
# At most two accepted words per central residual
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype J] {k : ℕ} {x y z : Bits I}
variable {c : Bits I → Bits J} {U V : Finset J} {p q r : Bits J}

theorem Middle.two (h : Middle c k) (hu : U.card ≤ 3*k) (hv : V.card ≤ 3*k)
    {A : Finset (Bits I)}
    (hp : ∀ x ∈ A, ∀ y ∈ A, positions (c x) (c y) ⊆ U ∨ positions (c x) (c y) ⊆ V) :
    A.card ≤ 2 := by
  by_contra! hbig
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
  have he := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (A.erase x).card)
  have he' := card_erase_of_mem hy
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((A.erase x).erase y).card)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have swap (p q : Bits J) : positions p q = positions q p := by
    ext j
    rw [differs,differs,ne_comm]
  have use (W : Finset J) (hw : W.card ≤ 3*k) :
      ¬((positions (c x) (c y) ⊆ W ∧ positions (c x) (c z) ⊆ W) ∨
        (positions (c x) (c y) ⊆ W ∧ positions (c y) (c z) ⊆ W) ∨
        (positions (c x) (c z) ⊆ W ∧ positions (c y) (c z) ⊆ W)) := by
    rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact h.no_triple hw hyx.symm hzx.symm hzy.symm a b
    · rw [swap] at a
      exact h.no_triple hw hyx hzy.symm hzx.symm a b
    · rw [swap] at a b
      exact h.no_triple hw hzx hzy hyx.symm a b
  have hl := use U hu
  have hr := use V hv
  have ha := hp x hx y hy
  have hb := hp x hx z hz
  have hd := hp y hy z hz
  tauto

theorem Middle.split (h : Middle c k)
    (hu : ∀ j ∈ U, c z j = c x j) (hv : ∀ j ∉ U, c z j = c y j) :
    positions (c x) (c y) ⊆ U ∨ positions (c x) (c y) ⊆ Uᶜ := by
  have he := h.rigid (z := z) (x := x) (y := y) fun j => by
    by_cases hj : j ∈ U
    · exact .inl (hu _ hj)
    exact .inr (hv _ hj)
  rcases he with rfl|rfl
  · left
    exact fun j hj => Classical.byContradiction fun hn => differs.mp hj (hv _ hn)
  · right
    exact fun j hj => mem_compl.mpr fun hn => differs.mp hj (hu _ hn).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
