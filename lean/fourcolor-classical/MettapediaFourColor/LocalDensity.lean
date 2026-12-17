import MettapediaFourColor.LocalDensityLoad
import MettapediaFourColor.LocalOpt

/-!
# Four fifths of the edges can cross the cut

The total sent by matched sites is twice their number. Free sites
absorb at most three units each. This proves the needed case of
the Bondy–Locke theorem (J. Graph Theory 10, 1986, 477–504).
-/
namespace FourColor.Augment.Local.Density
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {p q : V → F2} {x y z v w r s t : V}
variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem one (x : V) (l : G.Adj x y) (f : Free (req G p) y) :
    load G p x ≤ ∑ j, flow G p x j := by
  simpa only [flow,l,f,and_self,ite_true] using
    Finset.single_le_sum (f := flow G p x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y)

theorem relay (g : Geometry G) (u : Peak G p) (f : Free (req G p) x) :
    load G p x ≤ ∑ j, flow G p x j := by
  by_cases b : bad G p x
  · obtain ⟨y,z,v,_,h,_⟩ := b
    obtain ⟨w,wy,wz,t⟩ := last_neighbor g h.l h.r h.ne
    have e := (t w).mpr (.inr (.inl rfl))
    exact one x e (h.third g u e wy wz)
  rw [free_load f,ite_eq_right_iff.mpr (fun k => (b k).elim)]
  exact Nat.zero_le _

theorem export_two (g : Geometry G) (u : Peak G p) (e : (req G p).Adj x y) :
    2 ≤ ∑ j, flow G p x j := by
  obtain ⟨a,l,f⟩ := u.exit g e
  by_cases d : twicePaid G p x
  · simpa only [load,d,ite_true] using one x l f
  have ay : a ≠ y := fun q => f _ (q.symm ▸ e.symm)
  obtain ⟨b,ba,by',t⟩ := last_neighbor g l e.1 ay
  have m := (t b).mpr (.inr (.inl rfl))
  have n : Free (req G p) b := clear.mpr fun k =>
    d ⟨b,m,fun h => by' ((u.stable g).unique ⟨m,h⟩ e),⟨_,e⟩,k⟩
  have lower : (∑ j ∈ ({a,b} : Finset V), flow G p x j) ≤ ∑ j, flow G p x j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have busy' : busy G p x := ⟨_,e⟩
  rw [Finset.sum_pair ba.symm] at lower
  simpa [ba.symm,flow,f,n,l,m,load,busy',d] using lower

theorem local_bound (g : Geometry G) (u : Peak G p) (i : V) :
    (∑ j, flow G p j i) + 2 ≤
      (∑ j, flow G p i j) + if Free (req G p) i then 5 else 0 := by
  by_cases f : Free (req G p) i
  · have := intake g u f
    have := relay g u f
    rw [ite_eq_left f]
    omega
  obtain ⟨y,e⟩ := not_forall_not.mp f
  simpa [flow,f] using export_two g u e

theorem four_fifths (g : Geometry G) (u : Peak G p) :
    10 * size (req G p) ≤ 3 * Fintype.card V := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound g u i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm,← Finset.sum_filter] at s
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at s
  have b := count (u.stable g)
  have l : Fintype.card V * 2 ≤ rank (req G p) * 5 := by
    convert Nat.le_of_add_le_add_left s using 1
    unfold rank
    congr 3
  omega

end
end FourColor.Augment.Local.Density
