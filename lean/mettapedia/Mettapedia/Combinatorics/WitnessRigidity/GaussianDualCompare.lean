import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualPair

/-!
# Comparing the two points on one plane at their lowest exponents
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row} {u : Term}

theorem nonnegative (h : Tri i j k) (s : Hits y k) (a : F.Solves y) (l : 0 ≤ (y i).deg) :
    0 ≤ (y j).deg := by
  by_contra! p
  have e := congrArg (fun q : P => q.coeff (y j).deg) (s.sum h a)
  simp only [coeff_add,Finsupp.add_apply,coeff_sub,Finsupp.sub_apply,
    (F.side i).below (lt_of_lt_of_le p l),(F.side k).before _ p,F.center.before _ p,
    zero_add,sub_zero] at e
  exact (F.side j).at_start _ e

theorem lowest_le (h : Tri i j k) (a : F.Solves y) (b : F.Solves z)
    (s : Hits y k) (t : Hits z k) (p : (y i).deg < (z i).deg)
    (q : (y j).deg < (z j).deg) : (y j).deg ≤ (y i).deg := by
  by_contra! l
  have e := congrArg (fun r : P => r.coeff (y i).deg) ((s.sum h a).trans (t.sum h b).symm)
  simp only [coeff_add,Finsupp.add_apply,(F.side i).below p,(F.side j).below l,
    (F.side j).below (l.trans q),add_zero] at e
  exact (F.side i).at_start _ e

theorem matched (f : Full F S) (h : Tri i j k) (a : y ∈ S) (b : z ∈ S)
    (s : Hits y k) (t : Hits z k) (p : (y i).deg < (z i).deg)
    (q : (y j).deg < (z j).deg) : y j = -y i := by
  have d := le_antisymm (lowest_le h (f.ok _ a) (f.ok _ b) s t p q)
    (lowest_le h.swap (f.ok _ a) (f.ok _ b) s t q p)
  have e := congrArg (fun r : P => r.coeff (y i).deg)
    ((s.sum h (f.ok _ a)).trans (t.sum h (f.ok _ b)).symm)
  have r : (F.A i).coeff 0 = (F.A j).coeff 0 := equal f i j
  simp only [coeff_add,Finsupp.add_apply,(F.side i).below p,
    (F.side j).below (show (y i).deg < (z j).deg by omega),zero_add,Term.translate,
    d,sub_self,r] at e
  refine Term.ext d ?_
  apply mul_left_cancel₀ (F.side j).head
  rw [Term.phase_neg,mul_neg]
  exact eq_neg_of_add_eq_zero_right e

theorem Pairing.split (m : Pairing F G S v) (k : Idx) :
    0 ≤ (v k).deg := by
  have p := m.degree k
  have q := F.high k
  omega

theorem Pairing.low (m : Pairing F G S v) (h : Tri i j k)
    (p : y ∈ S) (s : Hits y k) (t : Hits (upside v y) i) : y j = -y i := by
  obtain ⟨z,q,g⟩ := m.gap k
  have a := m.right.ok _ (mem_image_of_mem _ p)
  have b := m.right.ok _ (mem_image_of_mem _ q)
  have neg := g.strict h b (equal m.right i j)
  have neg' := g.strict h.swap b (equal m.right j i)
  have le : 0 ≤ (upside v y k).deg := by
    unfold GaussianStar.Hits at s
    simpa [upside_deg,s] using m.split k
  have ge := nonnegative h.next.swap t a le
  have e : (upside v y i).deg = 0 := by unfold GaussianStar.Hits at t; simp [t]
  simp only [upside_deg] at neg neg' e ge
  exact matched m.left h p q s (m.back q g) (by omega) (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
