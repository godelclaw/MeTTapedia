import MettapediaFourColor.LocalPortHeightSeparator

/-!
# Count crossing edges from both ends
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {a : F2}
  {i j : V} {S R : Finset V}

variable [DecidableEq V] [DecidableRel G.Adj]

def useEdge (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) (i j : V) :=
  if G.Adj i j ∧ ¬(req G p).Adj i j then 1 else (0 : ℕ)

omit [DecidableEq V] [Fintype V] in
theorem tally (R : Finset V) (P : V → Prop) [DecidablePred P] :
    (∑ i ∈ R, if P i then 1 else (0 : ℕ)) = (R.filter P).card := by
  rw [← Finset.sum_filter,Finset.sum_const]
  simp

omit [DecidableEq V] in
theorem Wall.incoming (w : Wall G p a R) (g : Geometry G) (h : Good G p) :
    (∑ i ∈ plus p a R, ∑ j ∈ minus p a R, useEdge G p i j) =
    3 * (minus p a R).card := by
  rw [Finset.sum_comm,mul_comm,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun j m => ?_
  have eq : ∑ i ∈ plus p a R, useEdge G p i j = ∑ i, useEdge G p i j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ n
    exact ite_eq_right fun e => n (w.target m (Adj.symm e.1))
  rw [eq]
  simp only [useEdge,adj_comm (G := G) (v := j),adj_comm (G := req G p) (v := j),
    out_degree g (base h),ite_eq_left (avail.mp (w.free m))]

theorem Wall.exiting (w : Wall G p a R) (u : i ∈ plus p a R) :
    (∑ j, useEdge G p i j) =
      (∑ j ∈ minus p a R, useEdge G p i j) + (G.neighborFinset i \ R).card := by
  have b : G.neighborFinset i \ R = Finset.univ.filter (fun j => G.Adj i j ∧ j ∉ R) := by
    ext; simp
  rw [b,← tally,minus,Finset.sum_filter]
  rw [show (∑ j ∈ R, if p j ≠ a then useEdge G p i j else 0) =
    ∑ j, if j ∈ R then (if p j ≠ a then useEdge G p i j else 0) else 0 by
      conv_rhs => rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · by_cases s : j ∈ R
    · by_cases z : p j = a
      · simp [useEdge,s,z,show (req G p).Adj i j from
          ⟨e, (Finset.mem_filter.mp u).2.trans z.symm⟩]
      simp [s,z]
    simp [s,e,useEdge,w.crossing i j e (Finset.mem_filter.mp u).1 s]
  simp [useEdge,e]

theorem Wall.width (w : Wall G p a R) (g : Geometry G) (h : Good G p) :
    cost G R + 3 * (minus p a R).card + (pins G p a).card =
      3 * (plus p a R).card := by
  have outside : cost G R = ∑ i ∈ plus p a R, (G.neighborFinset i \ R).card := by
    rw [sum_exits]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi n
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j b
    rw [Finset.mem_sdiff,mem_neighborFinset] at b
    exact n (Finset.mem_filter.mpr ⟨hi,w.out _ _ b.1 hi b.2⟩)
  have both : (∑ i ∈ plus p a R, ∑ j, useEdge G p i j) =
      3 * (minus p a R).card + cost G R := by
    rw [← w.incoming g h,outside,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ m => w.exiting m
  have low : (∑ i ∈ plus p a R, ∑ j, useEdge G p i j) + (pins G p a).card =
      3 * (plus p a R).card := by
    rw [w.pinned,← tally,← Finset.sum_add_distrib,mul_comm,← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i _
    simp only [useEdge,out_degree g (base h),avail]
    split_ifs <;> rfl
  rw [both,add_comm _ (cost G R)] at low
  exact low

end Fence

end
end FourColor.Augment.Local.Port.Height
