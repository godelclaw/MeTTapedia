import MettapediaFourColor.LocalPortLevelingPair

/-!
# Introducing a new colour without separating the banks
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {k : ℕ} {a b : Colour} {w : Rails.Word (Fin k)}
  {U : Bool → Finset (Fin k)}

def revised (a b : Colour) (w : Rails.Word (Fin k)) (U : Bool → Finset (Fin k))
    (i : Rails.Port (Fin k)) : F2 :=
  before a b w i + if i.2 ∈ U i.1 then 1 else 0

def update (b : Colour) (w : Rails.Word (Fin k)) (U : Bool → Finset (Fin k)) :
    Rails.Word (Fin k) := fun i => if i.2 ∈ U i.1 then b else w i

theorem read_update (n : a ≠ b) (h : ∀ s, sample w a s (U s)) :
    after a b w (revised a b w U) = update b w U := by
  funext i
  have t := (show ∀ x y z : Colour, ∀ s e : Bool, x ≠ y → (e → z = x) →
    leanTo x y z s (sideBit x y z s + if e then 1 else 0) = (if e then y else z)
    by decide +kernel) a b (w i) i.1 (decide (i.2 ∈ U i.1)) n
    (fun p => (Finset.mem_filter.mp ((h i.1).1 (of_decide_eq_true p))).2)
  simpa only [after,revised,update,before,decide_eq_true_eq] using t

variable {V : Type} [DecidableEq V] {l : List (Rails.Port (Fin k))}
  {tag : Rails.Port (Fin k) → V}

theorem update_tally (h : ∀ s, sample w a s (U s))
    (e : ∀ v, charge tag true (U true) v = charge tag false (U false) v)
    (p : l.Nodup) (all : ∀ i, i ∈ l ↔ InPair a b w i) (v : V) :
    tally l tag (revised a b w U) v = tally l tag (before a b w) v := by
  let val (i : Rails.Port (Fin k)) : F2 :=
    if tag i = v then (if i.2 ∈ U i.1 then 1 else 0) else 0
  have sub : ∑ i ∈ l.toFinset, val i = ∑ i, val i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ne
    have d : i.2 ∉ U i.1 := by
      intro q
      exact ne (List.mem_toFinset.mpr ((all i).mpr
        (.inl (Finset.mem_filter.mp ((h i.1).1 q)).2)))
    simp [val,d]
  have side (s) : ∑ i, val (s,i) = charge tag s (U s) v := by
    have lift : ∀ i, val (s,i) =
        if i ∈ U s then (if tag (s,i) = v then 1 else 0) else 0 := by
      intro i
      unfold val; dsimp; split_ifs <;> rfl
    simp only [lift,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,charge]
  have zero : ∑ i ∈ l.toFinset, val i = 0 := by
    rw [sub,Fintype.sum_prod_type,Fintype.sum_bool,side,side,e]
    exact (by decide +kernel : ∀ x : F2, x+x = 0) _
  unfold tally
  rw [← List.sum_toFinset _ p,← List.sum_toFinset _ p]
  simp only [revised,ite_add_zero,Finset.sum_add_distrib]
  exact add_eq_left.mpr zero

end Leveling

end
end FourColor.Augment.Local.Port.Height
