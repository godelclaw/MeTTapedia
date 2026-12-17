import MettapediaFourColor.LocalHelixSpine

/-! # Rectangular meshes in the three paths

One row uses d consecutive indices on a single arm. The next row
uses the previous arm, so each column is a sequence of contacts.
Rows have disjoint height intervals even when their arms coincide. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

variable {W : Type} {H : SimpleGraph W} {k : ℕ}

structure Mesh (H : SimpleGraph W) (k : ℕ) where
  node : Fin k × Fin k → W
  unique : Function.Injective node
  across : ∀ i j t : Fin k, j.val+1 = t.val → H.Adj (node (i,j)) (node (i,t))
  down : ∀ i j t : Fin k, i.val+1 = t.val → H.Adj (node (i,j)) (node (t,j))

def lane (i : ℕ) : Arm := ⟨(2*i)%3,by omega⟩

theorem lane_up (i : ℕ) : succ (lane (i+1)) = lane i := by
  apply Fin.ext
  change ((2*(i+1))%3+1)%3 = (2*i)%3
  omega


def cell (h : d * d ≤ n) (x : Fin d × Fin d) : Point n :=
  (lane x.1.val,⟨x.1.val*d + x.2.val,by
    have := Nat.mul_le_mul_right d (show x.1.val+1 ≤ d from x.1.isLt)
    rw [Nat.add_mul,one_mul] at this
    omega⟩)

theorem cell_sep (i j : Fin d × Fin d) (e : i.1 < j.1) :
    i.1.val*d + i.2.val < j.1.val*d + j.2.val := by
  have b := Nat.mul_le_mul_right d (show i.1.val+1 ≤ j.1.val from e)
  rw [Nat.add_mul,one_mul] at b
  omega

def mesh (L : Arm → Stair n d) (h : d * d ≤ n) : Mesh (graph L) d where
  node := cell h
  unique := by
    intro x y e
    have eq : x.1.val*d + x.2.val = y.1.val*d + y.2.val := congrArg (fun z => z.2.val) e
    rcases lt_trichotomy x.1 y.1 with t|t|t
    · exact (cell_sep x y t).ne eq |>.elim
    · rw [t] at eq
      exact Prod.ext t (Fin.ext (Nat.add_left_cancel eq))
    exact (cell_sep y x t).ne eq.symm |>.elim
  across := by
    intro i j t e
    apply (fromRel_adj _ _ _).mpr
    refine ⟨fun z => ?_,.inl (.inl ⟨rfl,?_⟩)⟩
    · have eq : i.val*d+j.val=i.val*d+t.val := congrArg (fun q => q.2.val) z
      omega
    change i.val*d+j.val+1=i.val*d+t.val
    omega
  down := by
    intro i j t e
    have b : t.val*d+j.val = i.val*d+j.val+d := by
      rw [← e,Nat.add_mul,one_mul]
      omega
    apply (fromRel_adj _ _ _).mpr
    refine ⟨fun z => ?_,.inr (.inr ⟨?_,?_⟩)⟩
    · have eq : i.val*d+j.val=t.val*d+j.val := congrArg (fun q => q.2.val) z
      omega
    · change lane i.val = succ (lane t.val)
      rw [← e,lane_up]
    exact ((L _).contact _ _).mpr ⟨Nat.le_of_lt_succ (Fin.isLt _),
      Nat.le_of_lt_succ (Fin.isLt _),.inr (.inr (.inl b))⟩

namespace Mesh

def cross (z : Mesh H k) (p : Fin k × Fin k) (v : W) :=
  ∃ q : Fin k × Fin k, (q.1 = p.1 ∨ q.2 = p.2) ∧ v = z.node q

theorem common (z : Mesh H k) (p q : Fin k × Fin k) :
    ∃ v, z.cross p v ∧ z.cross q v :=
  ⟨z.node (p.1,q.2),⟨(p.1,q.2),.inl rfl,rfl⟩,⟨(p.1,q.2),.inr rfl,rfl⟩⟩

private theorem along (f : Fin k → Prop) (e : ∀ i j : Fin k, i.val+1 = j.val → (f i ↔ f j))
    (i j : Fin k) : f i ↔ f j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have u (a : Fin (k+1)) : f 0 ↔ f a := by
      induction a using Fin.induction with
      | zero => rfl
      | succ i ih => exact ih.trans (e _ _ rfl)
    exact (u i).symm.trans (u j)

theorem solid (z : Mesh H k) (p : Fin k × Fin k) (f : W → Prop)
    (e : ∀ u v, z.cross p u → z.cross p v → H.Adj u v → (f u ↔ f v))
    {u v} (a : z.cross p u) (b : z.cross p v) : f u ↔ f v := by
  have one {w} (m : z.cross p w) : f (z.node p) ↔ f w := by
    obtain ⟨⟨i,j⟩,r,rfl⟩ := m
    rcases r with r|r
    · change i = p.1 at r
      subst i
      exact along (fun t => f (z.node (p.1,t))) (fun a b h => e _ _
        ⟨(p.1,a),.inl rfl,rfl⟩ ⟨(p.1,b),.inl rfl,rfl⟩ (z.across _ _ _ h)) p.2 j
    change j = p.2 at r
    subst j
    exact along (fun t => f (z.node (t,p.2))) (fun a b h => e _ _
      ⟨(a,p.2),.inr rfl,rfl⟩ ⟨(b,p.2),.inr rfl,rfl⟩ (z.down _ _ _ h)) p.1 i
  exact (one a).symm.trans (one b)

end Mesh

end FourColor.Augment.Local.Helix
