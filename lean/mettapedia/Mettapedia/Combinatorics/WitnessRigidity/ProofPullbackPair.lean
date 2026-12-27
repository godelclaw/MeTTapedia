import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackConsequence

/-!
# A tight binary derivation must merge two complete sets of private inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

def merges (F : Source X Y m) (i j : Fin m) (G : Test X Y) :=
  single G ∧ (∀ x y, F i x y → F j x y → G x y) ∧
    ∀ x y, exclusive F i x y ∨ exclusive F j x y → ¬G x y

theorem omitted (e : essential F) (h : RCC F n D) (size : 2*m = n+1)
    (wide : 2 ≤ m) :
    ∃ i j : Fin m, i ≠ j ∧
      ∀ x y, exclusive F i x y ∨ exclusive F j x y → ¬D m x y := by
  obtain ⟨t,l,c,b⟩ := h.cut (r := m+1) (by omega) (by omega)
  have present : m ∈ t := by
    by_contra v
    have sub : range m ⊆ t := by
      intro i hi
      obtain ⟨x,y,_,u⟩ := e ⟨i,mem_range.mp hi⟩
      obtain ⟨j,hj,z⟩ := c x y
      have ne : j ≠ m := fun a => v (a ▸ hj)
      have := l j hj
      have q := h.first ⟨j,by omega⟩
      change D j = _ at q
      rw [q] at z
      have f : j = i := congrArg Fin.val (u _ z)
      exact f ▸ hj
    have := card_le_card sub
    rw [card_range] at this
    omega
  have sub : t.erase m ⊆ range m := by
    intro i hi
    obtain ⟨ne,u⟩ := mem_erase.mp hi
    have := l i u
    exact mem_range.mpr (by omega)
  have large : 1 < #(range m \ t.erase m) := by
    rw [card_sdiff_of_subset sub,card_range]
    have := card_erase_add_one present
    omega
  have miss (i) (hi : i ∈ range m \ t.erase m) (x y)
      (u : exclusive F ⟨i,mem_range.mp (mem_sdiff.mp hi).1⟩ x y) : ¬ D m x y := by
    obtain ⟨j,hj,z⟩ := c x y
    by_cases v : j = m
    · exact v ▸ z
    have q := h.first ⟨j,mem_range.mp (sub (mem_erase.mpr ⟨v,hj⟩))⟩
    change D j = _ at q
    rw [q] at z
    have f : j = i := congrArg Fin.val (u.2 _ z)
    exact ((mem_sdiff.mp hi).2 (f ▸ mem_erase.mpr ⟨v,hj⟩)).elim
  obtain ⟨i,hi,j,hj,nij⟩ := one_lt_card.mp large
  exact ⟨⟨i,mem_range.mp (mem_sdiff.mp hi).1⟩,⟨j,mem_range.mp (mem_sdiff.mp hj).1⟩,
    fun a => nij (congrArg Fin.val a),fun x y p => p.elim (miss i hi x y) (miss j hj x y)⟩

theorem first_merge (e : essential F) (h : RCC F n D) (size : 2*m = n+1)
    (wide : 2 ≤ m) : ∃ i j, i ≠ j ∧ merges F i j (D m) := by
  obtain ⟨i,j,ne,bad⟩ := omitted e h size wide
  obtain ⟨p,q,l,r,t⟩ := h.steps m le_rfl (by omega)
  let a := (⟨p,l⟩ : Fin m)
  let b := (⟨q,r⟩ : Fin m)
  have step (x y) : F a x y → F b x y → D m x y := by
    rw [← h.first,← h.first b]
    exact t x y
  have pick (k) (v : k = i ∨ k = j) : a = k ∨ b = k := by
    obtain ⟨x,y,g⟩ := e k
    by_contra! n
    exact bad x y (by rcases v with rfl|rfl <;> tauto)
      (step x y (by_contra (fun z => n.1 (g.2 _ z))) (by_contra (fun z => n.2 (g.2 _ z))))
  have pi := pick i (Or.inl rfl)
  have pj := pick j (Or.inr rfl)
  refine ⟨i,j,ne,h.lines m (by omega),?_,bad⟩
  intro x y g v
  apply step <;> grind

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
