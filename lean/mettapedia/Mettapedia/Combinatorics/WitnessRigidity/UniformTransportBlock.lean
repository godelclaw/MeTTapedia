import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportValue

/-!
# Two matchings with identical endpoint sets

The transfer unit is a pair of bijections on the same two subsets. The
subsets can be much smaller than the original supports.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*}

def rows (a : Finset (X × Y)) := a.image Prod.fst

def cols (a : Finset (X × Y)) := a.image Prod.snd

def Single (a : Finset (X × Y)) : Prop :=
  (rows a).card = a.card ∧ (cols a).card = a.card

structure Block (X Y : Type*) where
  a : Finset (X × Y)
  b : Finset (X × Y)
  live : a.Nonempty
  left : Single a
  right : Single b
  row : rows a = rows b
  col : cols a = cols b

def mark {A : Type*} (s : Finset A) : A → ℝ := fun z => if z ∈ s then 1 else 0

def Within (s : Finset (X × Y)) (π : X × Y → ℝ) : Prop :=
  ∀ z ∈ s, 0 < π z

theorem Block.count (B : Block X Y) : B.b.card = B.a.card :=
  B.right.1.symm.trans ((congrArg card B.row.symm).trans B.left.1)

theorem Block.pos (B : Block X Y) : 0 < B.a.card := card_pos.mpr B.live

theorem mark_nn {A : Type*} (s : Finset A) (z : A) : 0 ≤ mark s z := by
  unfold mark
  split <;> norm_num

theorem mark_sum {A : Type*} [Fintype A] (s : Finset A) :
    ∑ z, mark s z = s.card := by
  simp [mark]

theorem mark_pos {A : Type*} {s : Finset A} {z : A} : 0 < mark s z ↔ z ∈ s := by
  by_cases hz : z ∈ s <;> simp [mark,hz]

variable [Fintype X] [Fintype Y]

theorem Single.joint {s : Finset (X × Y)} (h : Single s) :
    Joint (mark (rows s)) (mark (cols s)) (mark s) := by
  refine ⟨mark_nn _,?_,?_⟩
  · intro x
    by_cases hx : x ∈ rows s
    · obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
      rw [sum_eq_single v]
      · simp [mark,hu,hx]
      · intro w _ hw
        have hn : (u,w) ∉ s := fun hh =>
          hw (congrArg Prod.snd (card_image_iff.mp h.1 hh hu rfl))
        simp [mark,hn]
      simp
    have hn (y : Y) : (x,y) ∉ s := fun hh => hx (mem_image_of_mem _ hh)
    simp [mark,hx,hn]
  intro y
  by_cases hy : y ∈ cols s
  · obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hy
    rw [sum_eq_single u]
    · simp [mark,hu,hy]
    · intro w _ hw
      have hn : (w,v) ∉ s := fun hh =>
        hw (congrArg Prod.fst (card_image_iff.mp h.2 hh hu rfl))
      simp [mark,hn]
    simp
  have hn (x : X) : (x,y) ∉ s := fun hh => hy (mem_image_of_mem _ hh)
  simp [mark,hy,hn]

theorem Block.other (B : Block X Y) :
    Joint (mark (rows B.a)) (mark (cols B.a)) (mark B.b) := by
  rw [B.row,B.col]
  exact B.right.joint


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
