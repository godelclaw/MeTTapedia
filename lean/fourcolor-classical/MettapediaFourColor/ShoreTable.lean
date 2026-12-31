import MettapediaFourColor.LocalPortPushHall

/-!
# Reassembling two shores with one spare colour on each rim

Each side has its own unused boundary colour. A global relabelling
works just when the three by three contact table misses two pairs
in distinct rows and columns.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {K : Set W} {p q r : W → Ink} {a b c d : Ink}
open Finset
abbrev Matrix := Ink → Ink → Prop
variable {M : Matrix}

def Escapes (M : Matrix) (a b : Ink) :=
  ∃ i j k l, i ≠ a ∧ k ≠ a ∧ j ≠ b ∧ l ≠ b ∧ i ≠ k ∧ j ≠ l ∧
    ¬ M i j ∧ ¬ M k l

def Crowded (M : Matrix) (b : Ink) :=
  ∃ i j, i ≠ j ∧ ∀ k, k ≠ b → M i k ∧ M j k

structure Spare (M : Matrix) (a b : Ink) : Prop where
  row : ∀ i j, M i j → i ≠ a
  col : ∀ i j, M i j → j ≠ b

theorem order : (univ : Finset Ink).card = 4 := by decide +kernel

theorem Spare.crowded (s : Spare M a b) :
    Push.Block M ↔ Crowded M b ∨ Crowded (flip M) a := by
  constructor
  · rintro ⟨A,B,size,all⟩
    have h := card_le_univ A
    have k := card_le_univ B
    have four : Fintype.card Ink = 4 := order
    obtain ⟨i,u⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨j,v⟩ := card_pos.mp (show 0 < B.card by omega)
    have l : A ⊆ univ.erase a := fun x hx =>
      mem_erase.mpr ⟨s.row _ _ (all _ hx j v),mem_univ _⟩
    have r : B ⊆ univ.erase b := fun y hy =>
      mem_erase.mpr ⟨s.col _ _ (all i u _ hy),mem_univ _⟩
    have n (x : Ink) : (univ.erase x).card = 3 := by
      rw [card_erase_of_mem (mem_univ _),order]
    have m := card_le_card l
    have w := card_le_card r
    rw [n] at m w
    by_cases three : B.card = 3
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
      have eq := eq_of_subset_of_card_le r (by rw [n]; omega)
      refine .inl ⟨x,y,ne,fun z hz => ?_⟩
      have hz' : z ∈ B := eq.symm ▸ (mem_erase.mpr ⟨hz,mem_univ _⟩)
      exact ⟨all x hx z hz',all y hy z hz'⟩
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    have eq := eq_of_subset_of_card_le l (by rw [n]; omega)
    refine .inr ⟨x,y,ne,fun z hz => ?_⟩
    have hz' : z ∈ A := eq.symm ▸ (mem_erase.mpr ⟨hz,mem_univ _⟩)
    exact ⟨all z hz' x hx,all z hz' y hy⟩
  rintro (⟨x,y,h,r⟩|⟨x,y,h,r⟩)
  · refine ⟨{x,y},univ.erase b,?_,?_⟩
    · rw [card_pair h,card_erase_of_mem (mem_univ _),order]
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|e
    · exact (r j (mem_erase.mp hj).1).1
    rw [mem_singleton.mp e]
    exact (r j (mem_erase.mp hj).1).2
  refine ⟨univ.erase a,{x,y},?_,?_⟩
  · rw [card_pair h,card_erase_of_mem (mem_univ _),order]
  intro i hi j hj
  rcases mem_insert.mp hj with rfl|e
  · exact (r i (mem_erase.mp hi).1).1
  rw [mem_singleton.mp e]
  exact (r i (mem_erase.mp hi).1).2

theorem Spare.pairs (s : Spare M a b) : ¬Push.Block M ↔ Escapes M a b := by
  constructor
  · intro h
    obtain ⟨σ,ok⟩ := (Push.align _).mpr h
    have many : 1 < ((univ.erase a).erase (σ.symm b)).card := by
      by_cases eq : σ.symm b ∈ univ.erase a
      · rw [card_erase_of_mem eq,card_erase_of_mem (mem_univ _),order]
        decide
      rw [erase_eq_of_notMem eq,card_erase_of_mem (mem_univ _),order]
      decide
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
    have got {z} (u : z ∈ (univ.erase a).erase (σ.symm b)) : z ≠ a ∧ σ z ≠ b :=
      ⟨(mem_erase.mp (mem_erase.mp u).2).1,
        fun he => (mem_erase.mp u).1 (σ.eq_symm_apply.mpr he)⟩
    exact ⟨x,σ x,y,σ y,(got hx).1,(got hy).1,(got hx).2,(got hy).2,ne,
      σ.injective.ne ne,ok x,ok y⟩
  rintro ⟨i,j,k,l,ia,ka,jb,lb,ik,jl,u,v⟩ block
  rcases s.crowded.mp block with ⟨x,y,h,r⟩|⟨x,y,h,r⟩
  · have x0 := fun (e : i = x) => u (e.symm ▸ (r j jb).1)
    have x1 := fun (e : k = x) => v (e.symm ▸ (r l lb).1)
    have y0 := fun (e : i = y) => u (e.symm ▸ (r j jb).2)
    have y1 := fun (e : k = y) => v (e.symm ▸ (r l lb).2)
    have xa := s.row x j (r j jb).1
    have ya := s.row y j (r j jb).2
    have small := card_le_univ ({x,y,i,k,a} : Finset Ink)
    simp [← card_univ,order,h,Ne.symm x0,Ne.symm y0,Ne.symm x1,Ne.symm y1,
      xa,ya,ik,ia,ka] at small
  have x0 := fun (e : j = x) => u (e.symm ▸ (show M i x from (r i ia).1))
  have x1 := fun (e : l = x) => v (e.symm ▸ (show M k x from (r k ka).1))
  have y0 := fun (e : j = y) => u (e.symm ▸ (show M i y from (r i ia).2))
  have y1 := fun (e : l = y) => v (e.symm ▸ (show M k y from (r k ka).2))
  have xb := s.col i x (r i ia).1
  have yb := s.col i y (r i ia).2
  have small := card_le_univ ({x,y,j,l,b} : Finset Ink)
  simp [← card_univ,order,h,Ne.symm x0,Ne.symm y0,Ne.symm x1,Ne.symm y1,
    xb,yb,jl,jb,lb] at small

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
