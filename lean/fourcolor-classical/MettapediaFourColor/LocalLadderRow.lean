import MettapediaFourColor.LocalLadderGraph

/-! Ordered meridians, in the coordinates of either cap. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem adjacent_vert {t u : Row k} (a : t.val + 1 = u.val) (j : I k) :
    (graph k).Adj (bar t j) (bar u j) := ⟨2,port_down a j⟩
theorem rung (t : Row k) (j : I k) : (graph k).Adj (bar t j) (bar t (mate t j)) :=
  hit (bar t j) 1
theorem crossbar (b q : Bool) (y : Y k) :
    (graph k).Adj (tie b q y) (tie b (!q) y) := hit (tie b q y) 1
theorem near_lo (b q : Bool) (y : Y k) :
    (graph k).Adj (tie b q y) (post b q (lo y)) := hit (tie b q y) 0
theorem near_hi (b q : Bool) (y : Y k) :
    (graph k).Adj (tie b q y) (post b q (hi y)) := hit (tie b q y) 2

def index (b : Bool) (t : Row k) : Row k :=
  ⟨if b then h k - t.val else t.val,by split <;> omega⟩

@[simp] theorem index_index (b : Bool) (t : Row k) : index b (index b t) = t := by
  apply Fin.ext
  cases b <;> simp [index]
  omega

@[simp] theorem index_end (b : Bool) : index b (endAt k false) = endAt k b := by
  cases b <;> simp [index,endAt]

theorem index_parity (b : Bool) (t : Row k) : (index b t).val % 2 = t.val % 2 := by
  simp only [index,h]
  have z : t.val < 2*k+12+1 := t.isLt
  split_ifs <;> omega

def level (b : Bool) : V k → ℕ
  | .inl (t,_) => (index b t).val + 1
  | .inr (.inl (p,_,_)) | .inr (.inr (p,_,_)) => if b = p then 0 else h k + 2

def line (b : Bool) (t : Row k) (j : I k) := bar (index b t) j

@[simp] theorem line_level (b : Bool) (t : Row k) (j : I k) :
    level b (line b t j) = t.val + 1 := by simp [line,level,bar]

theorem edge_line (b : Bool) {t u : Row k} (a : t.val + 1 = u.val) (j : I k) :
    (graph k).Adj (line b t j) (line b u j) := by
  cases b
  · exact adjacent_vert a j
  exact (adjacent_vert (t := index true u) (u := index true t)
    (by simp only [index,ite_true]; omega) j).symm

theorem edge_end (b : Bool) (j : I k) :
    (graph k).Adj (cap b j) (line b (endAt k false) j) := by
  rw [line,index_end]
  exact ⟨_,at_cap b j⟩

theorem rung_line (b : Bool) (t : Row k) (j : I k) :
    (graph k).Adj (line b t j) (line b t (mate t j)) := by
  rw [← mates (index_parity b t)]
  exact rung _ _

theorem edge_post (b q : Bool) (x : X k) :
    (graph k).Adj (post b q x) (foot b q (mid x)) := hit (post b q x) 1

@[simp] theorem index_far (b : Bool) :
    index b (endAt k true) = endAt k (!b) := by
  cases b <;> simp [index,endAt]

theorem through (b : Bool) (j : I k) :
    (graph k).Adj (line b (endAt k true) j) (cap (!b) j) := by
  rw [line,index_far]
  exact ⟨_,tip _ _⟩

theorem length_sum (v : V k) (b : Bool) : level b v + level (!b) v = h k + 2 := by
  rcases v with ⟨t,j⟩|⟨p,q,x⟩|⟨p,q,y⟩
  · cases b <;> simp [level,index] <;> omega
  · cases b <;> cases p <;> simp [level]
  cases b <;> cases p <;> simp [level]

theorem nearer (v : V k) : ∃ b, level b v ≤ k+7 := by
  have t := length_sum v false
  unfold h at t
  by_cases z : level false v ≤ k+7
  · exact ⟨false,z⟩
  exact ⟨!false,by omega⟩

end
end FourColor.Augment.Local.Ladder
