import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFork

/-!
# Counting visits to the two outgoing edges of the root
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

def toll (a b : ℝ) (f : G.Vertex → ℝ) (i j : G.Vertex) :=
  (if i = G.root ∧ j = G.first then a else 0) +
  (if i = G.root ∧ j = G.second then b else 0) + (f i - f j)

def visits (x y : Fin n → G.Vertex) (z : G.Vertex) :=
  (univ.filter fun k => x k = G.root ∧ y k = z).card

def depth (i : ℕ) := if i < G.b then i else G.l+(i+1-G.b)

theorem depth_zero : G.depth 0 = 0 := ite_eq_left (by have := G.right; omega)
theorem depth_first : G.depth G.first.val + 1 = G.l + G.x := by
  have := G.beyond
  have := G.left
  change G.depth (G.sites-1) + 1 = _
  unfold depth sites at *
  split <;> omega
theorem depth_second : G.depth G.second.val + 1 = G.b := by
  have := G.right
  change G.depth (G.b-1) + 1 = _
  unfold depth
  split <;> omega
theorem depth_parent (i : ℕ) (hi : 0 < i) : G.depth (G.parent i) + 1 = G.depth i := by
  have := G.join
  unfold depth parent
  split_ifs <;> omega

theorem tick (i j : G.Vertex) (h : G.graph i j) :
    G.toll (G.l+G.x:ℕ) G.b (fun i => (G.depth i.val : ℝ)) i j ≤ 1 := by
  simp only [toll]
  rcases h with he|⟨rfl,h|h⟩|⟨hne,hp⟩
  · rw [he]
    simp [show ¬(j = G.root ∧ j = G.first) from
      fun h => G.root_first (h.1.symm.trans h.2),show ¬(j = G.root ∧ j = G.second) from
      fun h => G.root_second (h.1.symm.trans h.2)]
  · subst j
    rw [← G.depth_first,show G.root.val = 0 from rfl,depth_zero]
    simp only [G.different,and_false,ite_false,and_self,ite_true,Nat.cast_zero,Nat.cast_add,
      Nat.cast_one]
    linarith
  · subst j
    rw [show G.root.val = 0 from rfl,depth_zero]
    have hh : (G.depth G.second.val : ℝ) + 1 = G.b := by exact_mod_cast G.depth_second
    simp only [G.different.symm,and_false,ite_false,and_self,ite_true,Nat.cast_zero]
    linarith
  rw [hp,← G.depth_parent i.val ((G.off i).mp hne)]
  simp only [hne,false_and,ite_false,Nat.cast_add,Nat.cast_one]
  linarith

variable {G} {H : ℕ} {x y : Fin n → G.Vertex}

theorem count (hx : Balanced univ x y) (a b : ℝ) (f : G.Vertex → ℝ) :
    bill (G.toll a b f) x y =
      G.visits x y G.first * a + G.visits x y G.second * b := by
  rw [bill]
  simp only [toll,sum_add_distrib,sum_sub_distrib,hx.sum f,sub_self,add_zero,
    ← sum_filter,sum_const,nsmul_eq_mul,visits]

theorem Values.total (v : Values G H) (hx : Balanced univ x y) :
    bill v.cost x y =
      G.visits x y G.first * (v.fst:ℝ) + G.visits x y G.second * (v.snd:ℝ) := by
  rw [← count hx _ _ (fun i => (v.potential i.val : ℝ))]
  congr 1
  funext i j
  simp [cost,fee,toll]

theorem length_bound (hx : Balanced univ x y) (h : Power _ G.graph x y) :
    G.visits x y G.first * (G.l+G.x) + G.visits x y G.second * G.b ≤ n := by
  have hh := sum_le_sum (s := univ) (fun i _ => G.tick _ _ (h i))
  rw [← bill,count hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh

end Paths

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
