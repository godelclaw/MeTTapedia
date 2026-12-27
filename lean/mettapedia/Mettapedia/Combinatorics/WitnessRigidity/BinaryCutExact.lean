import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutBoxes

/-!
# Optimal partition sizes and exact bit cost for independent nonzero columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank
open scoped Classical

variable {X Y I K : Type*} [Field K] [Fintype I] {R : X → Y → Prop}
  {f : Y → Option I} {g : I → X → Prop}

theorem positive (h : Describes R f g) : Partition R (Fintype.card I) := by
  apply certify g (fun i y => f y = some i)
  · intro x y
    simpa only [and_comm] using h x y
  intro _ i j x y _ hi _ hj
  exact Option.some.inj (hi.symm.trans hj)

theorem negative (h : Describes R f g) : Partition (opposite R) (Fintype.card I+1) := by
  rw [← Fintype.card_option]
  apply certify (fun i x => ¬Option.elim i False (fun j => g j x)) (fun i y => i = f y)
  · intro x y
    simp only [opposite,h x y]
    cases e : f y <;> simp
  intro _ i j _ _ _ a _ b
  exact a.trans b.symm

def optimal (R : X → Y → Prop) (n : ℕ) :=
  IsLeast {k | Partition R k} n ∧ IsLeast {k | Partition (opposite R) k} (n+1)

theorem separate [Fintype X] [Fintype Y] (h : Describes R f g)
    (rk : (table K R).rank = Fintype.card I)
    (x : X) (y : Y) (row : ∀ j, ¬ R x j) (col : ∀ i, ¬ R i y) :
    optimal R (Fintype.card I) := by
  refine ⟨⟨positive h,fun _ e => ?_⟩,⟨negative h,fun _ e => ?_⟩⟩
  · exact rk.ge.trans (partition_rank K e)
  rw [← rk,← complement K x y row col]
  exact partition_rank K e

theorem depth_floor [Fintype X] [Fintype Y] {n d : ℕ}
    (rk : (table K R).rank = n) (pos : 0 < n)
    (x : X) (y : Y) (row : ∀ j, ¬ R x j) (col : ∀ i, ¬ R i y)
    (ok : Computes R d) : Nat.clog 2 (n+1) + 1 ≤ d := by
  obtain ⟨t,e,b⟩ := ok
  have l := (charge K t).trans (Nat.pow_le_pow_right (by decide) b)
  rw [e,complement K x y row col,rk] at l
  cases d with
  | zero => simp only [pow_zero] at l; omega
  | succ d =>
    apply Nat.succ_le_succ
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ] at l
    omega

theorem exact_depth [Fintype X] [Fintype Y] (h : Describes R f g)
    (rk : (table K R).rank = Fintype.card I) (pos : 0 < Fintype.card I)
    (x : X) (y : Y) (row : ∀ j, ¬ R x j) (col : ∀ i, ¬ R i y) :
    IsLeast {d | Computes R d} (Nat.clog 2 (Fintype.card I+1)+1) :=
  ⟨short h,fun _ ok => depth_floor rk pos x y row col ok⟩

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
