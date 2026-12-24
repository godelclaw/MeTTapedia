import MettapediaFourColor.LocalPortRegionJointWalk

/-!
# The crossing parity is fixed by the starting matching

Count once for every covered vertex on a shore. Internal edges
contribute twice, leaving the number of selected cut edges modulo two.
The starting perfect matching fixes this bit on both shores.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

open Mettapedia.GraphTheory.FourColor
attribute [local instance] Classical.propDecidable
variable [Fintype V]

def bit (S : V → Prop) (M : SimpleGraph V) (i j : V) : F2 :=
  if S i ∧ ¬ S j ∧ M.Adj i j then 1 else 0

def parity (S : V → Prop) (M : SimpleGraph V) : F2 := ∑ i, ∑ j, bit S M i j

theorem flip (S : V → Prop) (M : SimpleGraph V) :
    parity (fun x => ¬ S x) M = parity S M := by
  unfold parity
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    have e : M.Adj i j ↔ M.Adj j i := M.adj_comm i j
    simp [bit,e,and_left_comm]

theorem Covers.count (a : Covers K S true M) :
    parity S M = ∑ i, if S i then (1 : F2) else 0 := by
  let w := fun i j => if S i ∧ S j ∧ M.Adj i j then (1 : F2) else 0
  have runs : Route.Runs M w (fun i => ∑ j, w i j) := by
    refine ⟨fun i j => ?_,fun _ _ h => by simp [w,h],fun _ => rfl⟩
    have e : M.Adj i j ↔ M.Adj j i := M.adj_comm i j
    simp [w,e,and_left_comm]
  have z := runs.even (fun _ => True) (fun _ _ _ _ => trivial)
  simp only [ite_true] at z
  unfold parity
  refine Eq.trans (congrArg (fun t => (∑ i, ∑ j, bit S M i j) + t) z |>.trans (add_zero _)).symm ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S i
  · have u : Here S true i := by simpa [Here] using h
    obtain ⟨k,e⟩ := a.hit i u
    rw [← Finset.sum_add_distrib,Finset.sum_eq_single k]
    · by_cases s : S k <;> simp [bit,w,h,e,s]
    · intro j _ n
      have off : ¬ M.Adj i j := fun b => n (a.unique u b e)
      simp [bit,w,off]
    simp
  simp [bit,w,h]

theorem Covers.parity_eq (a : Covers K S b M) (f : Local.Full K F) :
    parity S M = parity S F := by
  cases b
  · have h : Covers K (fun x => ¬ S x) true M := by
      have d (i : V) : Here (fun x => ¬ S x) true i → Here S false i := by simp [Here]
      exact ⟨fun _ _ u e => a.sub (d _ u) e,fun _ _ _ u e t => a.unique (d _ u) e t,
        fun i u => a.hit i (d _ u)⟩
    rw [← flip S M,← flip S F]
    exact h.count.trans (covers f).count.symm
  exact a.count.trans (covers f).count.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
