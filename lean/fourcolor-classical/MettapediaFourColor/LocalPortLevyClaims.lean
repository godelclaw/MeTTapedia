import MettapediaFourColor.LocalPortLevyFill

/-! # Collecting the payments at a marked vertex -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem one (m : q ∈ s) (hp : G.Adj h p) (hq : G.Adj h q) (pq : G.Adj p q) :
    fee G s h p q ≤ bill G s h p := by
  simpa only [bill,due, hp,hq,pq, true_and,ite_true] using
    Finset.single_le_sum (f := due G s h p) (fun _ _ => Nat.zero_le _) m

omit [Fintype W] [DecidableEq W] in
theorem two (m : q ∈ s) (n : x ∈ s) (hp : G.Adj h p) (hq : G.Adj h q) (hx : G.Adj h x)
    (pq : G.Adj p q) (px : G.Adj p x) (ne : q ≠ x) :
    fee G s h p q + fee G s h p x ≤ bill G s h p := by
  classical
  have sub : ({q,x} : Finset W) ⊆ s := by simp [Finset.insert_subset_iff,m,n]
  have z := Finset.sum_le_sum_of_subset_of_nonneg (f := due G s h p)
    sub (fun _ _ _ => Nat.zero_le _)
  simpa [due,hp,hq,hx,pq,px,ne,bill] using z

omit [Fintype W] [DecidableEq W] in
theorem middle (hp : G.Adj h p) (i : Inside G s h p) : 4 ≤ bill G s h p := by
  obtain ⟨q,m,x,n,hq,hx,pq,px,d⟩ := i
  have a : Inside G s h p := mid_at m n hq hx pq px d
  exact (Nat.add_le_add (internal (q := q) a) (internal (q := x) a)).trans
    (two m n hp hq hx pq px d)

theorem single (a : h ∉ s) : bill G s h p ≤ income G s p :=
  Finset.single_le_sum (f := fun x => bill G s x p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_compl.mpr a)

theorem collect (a : x ∉ s) (b : y ∉ s) (n : x ≠ y) :
    bill G s x p + bill G s y p ≤ income G s p := by
  have sub : ({x,y} : Finset W) ⊆ sᶜ := by simp [Finset.insert_subset_iff,a,b]
  simpa [n,income] using Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun h => bill G s h p) sub (fun _ _ _ => Nat.zero_le _)

theorem collect_three (a : h ∉ s) (b : x ∉ s) (c : y ∉ s) (n : h ≠ x)
    (k : h ≠ y) (l : x ≠ y) :
    bill G s h p + (bill G s x p + bill G s y p) ≤ income G s p := by
  have sub : ({h,x,y} : Finset W) ⊆ sᶜ := by simp [Finset.insert_subset_iff,a,b,c]
  simpa [n,k,l,income] using Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun h => bill G s h p) sub (fun _ _ _ => Nat.zero_le _)

def Paid (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p : W) :=
  6 ≤ (income G s p : ℤ) + 2 * weight G s p

variable (sub : s ⊆ Fives G) (clear : Ray.Clear R s)
include geo
theorem leaf (small : (spokesIn G s p).card ≤ 1) : Paid G s p := by
  have run : (starts R s p).card ≤ (spokesIn G s p).card :=
    Finset.card_le_card fun _ a => mem_spokesIn.mpr
      ⟨(mem_starts.mp a).1,(mem_starts.mp a).2.choose_spec.1.1⟩
  rw [Paid,measure geo]
  omega

include sub clear
omit [DecidableEq W] in
theorem branch_mid (m : p ∈ s) (fork : Ray.Fork G s p) (out : h ∉ s) (hp : G.Adj h p) :
    Inside G s h p := by
  obtain ⟨r,o,rfl⟩ := RimAt.around geo
    (show G.degree p = 5 from (Finset.mem_filter.mp (sub m)).2) hp.symm
  obtain ⟨l,u⟩ := fork.flanks m o out clear
  exact mid_at l u (o.edge geo.triangular 0) (o.edge geo.triangular 4).symm
    (o.spoke 1) (o.spoke 4) (o.dist.ne (by decide))

theorem open_flanks (m : p ∈ s) : 2 ≤ (spokesIn G sᶜ p).card := by
  have d : G.degree p = 5 := (Finset.mem_filter.mp (sub m)).2
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  obtain ⟨r,o,_⟩ := RimAt.around geo d e
  have one_gap {w : Fin 5 → W} (l : RimAt R p w) :
      ∃ i : Fin 5, i.val ≤ 2 ∧ w i ∉ s := by
    by_contra! no
    exact clear m l (no 0 (by decide)) (no 1 (by decide)) (no 2 (by decide))
  obtain ⟨i,_,n⟩ := one_gap o
  obtain ⟨j,b,t⟩ := one_gap (o.add (i+1))
  have ne : j + (i+1) ≠ i := by
    rw [add_comm i,← add_assoc]
    have v : j+1 ≠ 0 := by fin_cases j <;> first | contradiction | decide
    exact fun eq => v (add_right_cancel (by simpa using eq : j+1+i = 0+i))
  exact Ray.pair (Finset.mem_compl.mpr n) (Finset.mem_compl.mpr t)
    (o.spoke i) (o.spoke _) (o.dist.ne ne.symm)

theorem branch (m : p ∈ s) (fork : Ray.Fork G s p) : Paid G s p := by
  have gap := open_flanks geo sub clear m
  obtain ⟨x,a,y,b,n⟩ := Finset.one_lt_card.mp gap
  obtain ⟨l,e⟩ := mem_spokesIn.mp a
  obtain ⟨t,f⟩ := mem_spokesIn.mp b
  have vx := Finset.mem_compl.mp l
  have vy := Finset.mem_compl.mp t
  have claim : 8 ≤ income G s p :=
    (Nat.add_le_add (middle e.symm (branch_mid geo sub clear m fork vx e.symm))
      (middle f.symm (branch_mid geo sub clear m fork vy f.symm))).trans (collect vx vy n)
  have := valence (G := G) s p
  have d : G.degree p = 5 := (Finset.mem_filter.mp (sub m)).2
  have run : (starts R s p).card ≤ (spokesIn G sᶜ p).card := by
    rw [same_runs geo]
    exact Finset.card_le_card fun _ z => mem_spokesIn.mpr
      ⟨(mem_starts.mp z).1,(mem_starts.mp z).2.choose_spec.1.1⟩
  unfold Ray.Fork at fork
  rw [Paid,measure geo]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
