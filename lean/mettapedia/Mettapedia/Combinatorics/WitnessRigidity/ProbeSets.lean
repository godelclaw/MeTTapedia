import Mettapedia.Combinatorics.WitnessRigidity.MomentEquations

/-!
# Local coefficient probes in the two highest layers

Arrange indices by the numbers of deletions and insertions from
the known top monomial D. At most two deletions are needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

def grid (D : Finset ι) (a b : ℕ) :=
  univ.filter fun T => (D \ T).card = a ∧ (T \ D).card = b

@[simp] theorem grid_mem : T ∈ grid D a b ↔ (D \ T).card = a ∧ (T \ D).card = b := by
  simp [grid]

omit [Fintype ι] in
theorem sizes (D T : Finset ι) :
    (D \ T).card + T.card = (T \ D).card + D.card := by
  rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]

theorem grid_card (D : Finset ι) (a b : ℕ) :
    (grid D a b).card = D.card.choose a * Dᶜ.card.choose b := by
  have inv (p : Finset ι × Finset ι)
      (hp : p ∈ powersetCard a D ×ˢ powersetCard b Dᶜ) :
      (D \ ((D \ p.1) ∪ p.2), ((D \ p.1) ∪ p.2) \ D) = p := by
    obtain ⟨⟨u,_⟩,⟨v,_⟩⟩ := (show (p.1 ⊆ D ∧ p.1.card = a) ∧ (p.2 ⊆ Dᶜ ∧ p.2.card = b)
      by simpa only [mem_product,mem_powersetCard] using hp)
    have no (i) (hi : i ∈ p.2) : i ∉ D := mem_compl.mp (v hi)
    ext i <;> simp only [mem_sdiff,mem_union] <;> grind
  rw [← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij' (fun T _ => (D \ T,T \ D)) (fun p _ => (D \ p.1) ∪ p.2)
  · intro T ht
    obtain ⟨u,v⟩ := grid_mem.mp ht
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,u⟩,
      mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,v⟩⟩
  · intro p hp
    rw [grid_mem,← show (fun t : Finset ι × Finset ι => t.1.card = a ∧ t.2.card = b) p =
      ((D \ ((D \ p.1) ∪ p.2)).card = a ∧ (((D \ p.1) ∪ p.2) \ D).card = b) from
        congrArg (fun t => t.1.card = a ∧ t.2.card = b) (inv p hp).symm]
    exact ⟨(mem_powersetCard.mp (mem_product.mp hp).1).2,
      (mem_powersetCard.mp (mem_product.mp hp).2).2⟩
  · intro T _
    ext
    simp
    tauto
  exact inv

def requested (D : Finset ι) :=
  (grid D 1 0 ∪ grid D 1 1) ∪ (grid D 2 1 ∪ grid D 2 2)

theorem requested_iff : T ∈ requested D ↔
    T ≠ D ∧ (D \ T).card ≤ 2 ∧ T.card ≤ D.card ∧ D.card ≤ T.card + 1 := by
  have z : T = D ↔ (D \ T).card = 0 ∧ (T \ D).card = 0 := by
    simp only [card_eq_zero,sdiff_eq_empty_iff_subset]
    exact ⟨by rintro rfl; simp, fun h => Subset.antisymm h.2 h.1⟩
  have := sizes D T
  simp only [requested,mem_union,grid_mem,ne_eq,z]
  omega

theorem requested_card (D : Finset ι) :
    (requested D).card = D.card * (Dᶜ.card + 1) + D.card.choose 2 * (Dᶜ.card + 1).choose 2 := by
  have dis : Disjoint (grid D 1 0 ∪ grid D 1 1) (grid D 2 1 ∪ grid D 2 2) := by
    simp only [disjoint_left,mem_union,grid_mem]
    intros
    omega
  have ds (k t : ℕ) : Disjoint (grid D k t) (grid D k (t+1)) := by
    simp only [disjoint_left,grid_mem]
    intros
    omega
  rw [requested,card_union_of_disjoint dis,card_union_of_disjoint (ds 1 0),
    card_union_of_disjoint (ds 2 1),grid_card,grid_card,grid_card,grid_card,Nat.choose_succ_succ]
  simp
  ring

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
