import MettapediaFourColor.LocalPortTollRead
import MettapediaFourColor.LocalPortTollPairs

/-!
# An angular correction cancels on the physical rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W} {n m : ℕ} [NeZero n] [NeZero m] {r : Fin n → W} {s : Fin m → W}

omit [NeZero n] in
theorem reading_tags (geo : WheelGeometricDomain.Data R) (r : Fin n → W) :
    Tagged (tags G r) := by
  intro i
  have := geo.minimum_degree (r i)
  unfold tags
  omega

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem measure (e : G.Adj x y) :
    (read R x y).d = G.degree x ∧ (read R x y).e = min (G.degree y) 7 := by
  obtain ⟨k,_,t,h,_,rfl,u⟩ := reading geo e
  rw [← u]
  exact ⟨h.symm,rfl⟩

theorem neighbours (e : G.Adj x y) :
    (read R x y).a = (read R y x).x ∧ (read R x y).x = (read R y x).a := by
  obtain ⟨k,_,t,_,a,r,u⟩ := reading geo e
  obtain ⟨l,_,s,_,b,z,v⟩ := reading geo e.symm
  have i := meet_first geo.triangular a b r z
  have j := meet_first geo.triangular b a z r
  rw [← u,← v]
  change min (G.degree (t (0+1))) 7 = min (G.degree (s (0-1))) 7 ∧
    min (G.degree (t (0-1))) 7 = min (G.degree (s (0+1))) 7
  rw [zero_add,zero_sub,zero_add,zero_sub,i,j]
  exact ⟨rfl,rfl⟩

theorem other (hr : RimAt R x r) (i : Fin n) :
    (read R (r i) x).y = (read R (r (i+1)) x).b := by
  obtain ⟨k,_,t,_,a,z,u⟩ := reading geo (hr.spoke i).symm
  obtain ⟨l,_,s,_,b,w,v⟩ := reading geo (hr.spoke (i+1)).symm
  have step := corner_tip geo.triangular (hr.order i) a z b w
  rw [← u,← v]
  change min (G.degree (t (0-2))) 7 = min (G.degree (s (0+2))) 7
  rw [zero_add,zero_sub,step]

omit geo [Finite W] in
theorem turn_back (w : Rim n) (i : Fin n) (t : ℕ) :
    (view w (i+1)).flip.forward t = - (view w i).forward t := by
  have one : i+1-1 = i := add_sub_cancel_right _ _
  have two : i+1-2 = i-1 := by rw [← one_add_one_eq_two]; abel
  have more : i+1+2 = i+3 := by
    rw [add_assoc,show (1 : Fin n)+2 = 3 by norm_num]
  have less : i+1-3 = i-2 := by rw [← show (1 : Fin n)+2 = 3 by norm_num]; abel
  unfold View.forward View.skew View.flip view
  simp only [one,two,more,less,show i+1+1 = i+2 by rw [add_assoc,one_add_one_eq_two]]
  split <;> abel

theorem total_at (size : G.degree x = n) (hr : RimAt R x r) :
    (∑ i, (read R x (r i)).meet (read R (r i) x)) = total (tags G r) := by
  have corner (i : Fin n) :
      (read R x (r (i+1))).flip.forward (read R (r (i+1)) x).b =
      -(read R x (r i)).forward (read R (r i) x).y := by
    rw [observe size hr,observe size hr,other geo hr]
    exact turn_back _ _ _
  let f (i : Fin n) := (read R x (r i)).flip.forward (read R (r i) x).b
  have adjust : (∑ i, f i) = -(∑ i, (read R x (r i)).forward (read R (r i) x).y) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => corner i
  have single : (∑ i, (read R x (r i)).bill) = total (tags G r) := by
    unfold total
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => by rw [observe size hr]; rfl
  unfold View.meet View.fee
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,single,adjust]
  abel

end

end FourColor.Augment.Local.Straight.Surround.Toll
