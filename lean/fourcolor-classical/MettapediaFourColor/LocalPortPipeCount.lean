import MettapediaFourColor.LocalPortPipeSignal

/-!
# Counting changes through a strip

A nonconstant cross-section differs from any constant in at least
two positions. Charge each difference to its own adjacent pair of
circumferential edges in the next 12-cycle.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g : Field n} {a : Ink}

theorem shift {A : Type} [AddCommMonoid A] (p : Column → A) :
    (∑ i : Column, p (i-1)) = ∑ i, p i := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-1 : Column)) p

theorem Legal.parity (h : Legal f) (j : Fin (n + 1)) : ∑ i, f.wire j i = 0 := by
  have eq (k : Fin n) : ∑ i, f.wire k.succ i = ∑ i, f.wire k.castSucc i := by
    simp_rw [fun i => (h.up k i).eq,fun i => (h.down k i).eq,
      Finset.sum_add_distrib,shift]
    exact add_comm _ _
  have aux (k : Fin (n + 1)) : ∑ i, f.wire k i = ∑ i, f.wire 0 i := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (eq k).trans ih
  rw [aux j,← aux (Fin.last n)]
  simp_rw [fun i => (h.cap i).eq, Finset.sum_add_distrib,shift,ink_twice]

def bit (a b : Ink) : ℕ := if a = b then 0 else 1

def dist {I : Type} [Fintype I] (p q : I → Ink) := ∑ i, bit (p i) (q i)

theorem point {I : Type} [Fintype I] {p q : I → Ink} (i : I) (m : p i ≠ q i) :
    1 ≤ dist p q := by
  have t := Finset.single_le_sum (f := fun j => bit (p j) (q j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [bit,ite_eq_right m,dist] using t

theorem apart {I : Type} [Fintype I] {p q : I → Ink} {i j : I} (ne : i ≠ j)
    (u : p i ≠ q i) (v : p j ≠ q j) : 2 ≤ dist p q := by
  classical
  have t := Finset.sum_le_sum_of_subset (f := fun k => bit (p k) (q k))
    (Finset.subset_univ {i,j})
  rw [Finset.sum_pair ne] at t
  simpa only [bit,ite_eq_right u,ite_eq_right v,dist] using t

theorem two_changes {I : Type} [Fintype I] {p q : I → Ink}
    (eq : ∑ i, p i = ∑ i, q i) (u : p ≠ q) :
    ∃ i j, i ≠ j ∧ p i ≠ q i ∧ p j ≠ q j := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp u
  by_contra! h
  have aux : ∑ j ∈ Finset.univ.erase i, p j = ∑ j ∈ Finset.univ.erase i, q j := by
    apply Finset.sum_congr rfl
    exact fun j hj => h i j (Finset.mem_erase.mp hj).1.symm hi
  rw [← Finset.add_sum_erase _ p (Finset.mem_univ i),
    ← Finset.add_sum_erase _ q (Finset.mem_univ i),aux] at eq
  exact hi (add_right_cancel eq)

theorem wires (hf : Legal f) (hg : Legal g) (s : Solid f a) (u : ¬Solid g a)
    (j : Fin (n + 1)) : ∃ i k, i ≠ k ∧ f.wire j i ≠ g.wire j i ∧ f.wire j k ≠ g.wire j k := by
  apply two_changes ((hf.parity j).trans (hg.parity j).symm)
  exact fun e => u (hg.propagate j (fun i => by rw [← e,s j]))

theorem Fork.cost {x y z u v w : Ink} (f : Fork x y z) (g : Fork u v w) :
    bit x u ≤ bit y v + bit z w := by
  rw [f.eq,g.eq]
  by_cases e : y = v
  · simp [bit,e]
  unfold bit
  rw [ite_eq_right e]
  split <;> omega

theorem Legal.charge (hf : Legal f) (hg : Legal g) (j : Fin n) :
    dist (f.wire j.castSucc) (g.wire j.castSucc) ≤
      dist (f.right j) (g.right j) + dist (f.left j) (g.left j) := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (hf.down j i).cost (hg.down j i)
  rw [Finset.sum_add_distrib,shift (fun i => bit (f.left j i) (g.left j i)),add_comm] at b
  exact b

end
end FourColor.Augment.Local.Port.Pipe
