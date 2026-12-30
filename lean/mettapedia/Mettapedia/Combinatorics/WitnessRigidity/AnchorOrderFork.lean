import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRamp

/-!
# A directed graph with two choices at one vertex and a unique way back
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Paths

variable (G : Paths)

abbrev Vertex := Fin G.sites

theorem beyond : G.b < G.sites := by
  unfold sites
  have := G.left
  omega

def root : G.Vertex := ⟨0,by have := G.beyond; omega⟩
def first : G.Vertex := ⟨G.sites-1,by have := G.beyond; omega⟩
def second : G.Vertex := ⟨G.b-1,by have := G.beyond; omega⟩

theorem off (i : G.Vertex) : i ≠ G.root ↔ 0 < i.val := by
  simp [root,Fin.ext_iff,Nat.pos_iff_ne_zero]

theorem root_first : G.root ≠ G.first := by
  apply Ne.symm
  rw [off]
  exact Nat.sub_pos_of_lt (by have := G.right; have := G.beyond; omega : 1 < G.sites)

theorem root_second : G.root ≠ G.second := by
  apply Ne.symm
  rw [off]
  exact Nat.sub_pos_of_lt G.right

theorem different : G.first ≠ G.second := by
  have := G.beyond
  have := G.right
  simp only [first,second,Ne,Fin.ext_iff]
  omega

def graph (i j : G.Vertex) :=
  i = j ∨ (i = G.root ∧ (j = G.first ∨ j = G.second)) ∨
    (i ≠ G.root ∧ j.val = G.parent i.val)

theorem refl (i : G.Vertex) : G.graph i i := .inl rfl

variable {G} {H : ℕ}

namespace Values

variable (v : Values G H)

def fee (i j : G.Vertex) : ℤ :=
  (if i = G.root ∧ j = G.first then v.fst else 0) +
  (if i = G.root ∧ j = G.second then v.snd else 0) +
  (v.potential i.val - v.potential j.val)

def cost (i j : G.Vertex) : ℝ := v.fee i j

theorem norm : Normal v.cost := by
  intro i
  simp [cost,fee,show ¬(i = G.root ∧ i = G.first) from
    fun h => G.root_first (h.1.symm.trans h.2),show ¬(i = G.root ∧ i = G.second) from
    fun h => G.root_second (h.1.symm.trans h.2)]

theorem left : |v.fst - v.potential G.first.val| ≤ H := by
  have hx := G.left
  have hs : G.b ≤ G.sites-1 := by have := G.beyond; omega
  rw [first_arm v G.first.val hs,show G.first.val+1-G.b = G.x-1 by
    change G.sites-1+1-G.b = _
    unfold sites
    omega]
  have h := unit H v.shared v.fst (G.x-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ G.x),finish v.long] at h

theorem right : |v.snd - v.potential G.second.val| ≤ H := by
  have hj := G.join
  have hh : G.l ≤ G.b-1 := by omega
  rw [second_arm v G.second.val hh (Nat.sub_lt (by omega) (by decide))]
  have h := unit H v.shared v.snd (G.b-1-G.l)
  rwa [show G.b-1-G.l+1 = G.b-G.l by omega,finish v.short] at h

theorem bounded : integral G.graph v.cost H := by
  intro i j hg
  refine ⟨⟨_,rfl⟩,?_⟩
  rcases hg with he|⟨rfl,h|h⟩|⟨hne,hp⟩
  · rw [he,v.norm,abs_zero]
    positivity
  · subst j
    simpa [cost,fee,G.different,root,at_zero,sub_eq_add_neg] using
      (show |(v.fst:ℝ) - v.potential G.first.val| ≤ H by exact_mod_cast v.left)
  · subst j
    simpa [cost,fee,G.different.symm,root,at_zero,sub_eq_add_neg] using
      (show |(v.snd:ℝ) - v.potential G.second.val| ≤ H by exact_mod_cast v.right)
  simp only [cost,fee,hne,false_and,ite_false,zero_add,hp]
  exact_mod_cast v.down _ ((G.off i).mp hne)

end Values

end Paths

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
