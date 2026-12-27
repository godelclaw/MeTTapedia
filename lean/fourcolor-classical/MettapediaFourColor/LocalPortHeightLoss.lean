import MettapediaFourColor.LocalPortHeightCharge

/-!
# Every surviving vertex sees one edge of each colour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y i j k l : V} {p q : Sym2 V → Ink} {a : Ink} {d : ℕ} {w : V → ℤ}
set_option synthInstance.maxSize 4096
variable (cubic : ∀ i, G.degree i = 3)
include cubic

theorem triple (ij : G.Adj i j) (ik : G.Adj i k) (il : G.Adj i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (p q : Sym2 V → Ink) (a : Ink) :
    loss G a p q i = difference a p q s(i, j) +
      (difference a p q s(i, k) + difference a p q s(i, l)) := by
  have b : s(i, j) ≠ s(i, k) := by simpa [ik.ne] using jk
  have c : s(i, j) ≠ s(i, l) := by simpa [il.ne] using jl
  have d : s(i, k) ≠ s(i, l) := by simpa [il.ne] using kl
  have t : G.incidenceFinset i = {s(i, j),s(i, k),s(i, l)} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [mem_incidenceFinset]
      rcases he with rfl|rfl|rfl
      · exact ⟨ij,Sym2.mem_mk_left _ _⟩
      · exact ⟨ik,Sym2.mem_mk_left _ _⟩
      exact ⟨il,Sym2.mem_mk_left _ _⟩
    rw [card_incidenceFinset_eq_degree,degree_instance_independent i _ _,cubic i]
    simp [b,c,d]
  rw [loss,t,Finset.sum_insert (by simp [b,c]),Finset.sum_pair d]

theorem inner (o : Opened G x y p) (u : Opened G x y q) (live : a ≠ 0)
    (hi : Interior x y i) : loss G a p q i = 0 := by
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans (cubic i))
  have m (z) : G.Adj i z ↔ z ∈ ({j,k,l} : Finset V) := by rw [← mem_neighborFinset,t]
  have ij := (m j).mpr (by simp)
  have ik := (m k).mpr (by simp)
  have il := (m l).mpr (by simp)
  have r (f : Sym2 V → Ink) (h : Opened G x y f) :
      count a (f s(i, j)) + count a (f s(i, k)) + count a (f s(i, l)) = 1 :=
    (show ∀ a b c d : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      b + (c+d) = 0 → count a b + count a c + count a d = 1 by decide +kernel)
      _ _ _ _ live (h.live hi ij) (h.live hi ik) (h.live hi il) (h.sum i hi j k l ij ik il jk jl kl)
  rw [triple cubic ij ik il jk jl kl]
  unfold difference
  have tp := r p o
  have := r q u
  omega

end
end FourColor.Augment.Local.Port.Height
