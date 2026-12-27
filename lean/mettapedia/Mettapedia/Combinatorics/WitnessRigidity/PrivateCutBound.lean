import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutLoss

/-!
# A long initial segment without a complete pair costs half its length in extra lines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {s : Finset ℕ} {r : ℕ}

theorem initial (h : RCC F n D) (e : essential F) (early : ∀ j ∈ s, j < m)
    (c : covers D s) : 2*m ≤ #s + #(secure F D s) := by
  have own (i : Fin m) (x y) (g : exclusive F i x y) (l) (hl : l ∈ s)
      (t : ¬ D l x y) : l = i.val := by
    have q := h.first ⟨l,early l hl⟩
    change D l = _ at q
    rw [q] at t
    exact congrArg Fin.val (g.2 _ t)
  have every (i : Fin m) : i.val ∈ s := by
    obtain ⟨x,y,g⟩ := e i
    obtain ⟨l,hl,t⟩ := c x y
    exact own i x y g l hl t ▸ hl
  have sub : range m ⊆ s := fun j hj => every ⟨j,mem_range.mp hj⟩
  have all : secure F D s = univ := eq_univ_of_forall (fun i =>
    mem_filter.mpr ⟨mem_univ _,i.val,every i,own i⟩)
  have lower := card_le_card sub
  rw [card_range] at lower
  rw [all,card_univ,Fintype.card_fin]
  omega

theorem propagate (h : RCC F n D) (e : essential F) (a : narrow F D r)
    {k : ℕ} (lo : m ≤ k) (hi : k ≤ r) (cap : r ≤ n)
    (early : ∀ j ∈ s, j < k) (c : covers D s) :
    3*m ≤ #s + #(secure F D s) + k := by
  induction k,lo using Nat.le_induction generalizing s with
  | base =>
    have := initial h e early c
    omega
  | succ k lo ih =>
    by_cases v : k ∈ s
    · obtain ⟨j,l,left,right,t⟩ := h.steps k lo (by omega)
      let P := ({j,l} : Finset ℕ)
      have step : join D k P := by
        intro x y g
        by_cases f : D j x y
        · exact ⟨l,by simp [P],fun b => g (t x y f b)⟩
        exact ⟨j,by simp [P],f⟩
      have prior (u) (hu : u ∈ s.erase k ∪ P) : u < k := by
        rcases mem_union.mp hu with old|new
        · obtain ⟨ne,b⟩ := mem_erase.mp old
          have := early u b
          omega
        rcases (show u = j ∨ u = l by simpa [P] using new) with rfl|rfl <;> assumption
      have small : #P ≤ 2 := card_le_two
      have prev := ih (by omega) prior (expand c step)
      have pay := potential step v c a (fun j u => (early j u).trans_le hi)
      omega
    have prior (u) (hu : u ∈ s) : u < k := by
      have := early u hu
      have : u ≠ k := fun z => v (z ▸ hu)
      omega
    have := ih (by omega) prior c
    omega

theorem delay (h : RCC F n D) (e : essential F) (a : narrow F D r)
    (lo : m ≤ r) (hi : r ≤ n) : 3*m + r ≤ 2*(n+1) := by
  obtain ⟨s,u,v,t⟩ := h.cut lo hi
  have := propagate h e a lo le_rfl hi u v
  have := secure_le a u v
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
