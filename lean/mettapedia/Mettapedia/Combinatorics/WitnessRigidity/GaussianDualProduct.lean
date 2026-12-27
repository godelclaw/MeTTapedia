import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualCompare

/-!
# Each matched point forces a product equation on the top phases and shifts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row} {u : Term}

namespace Pairing

theorem high (m : Pairing F G S v) (h : Tri i j k)
    (p : y ∈ S) (s : Hits y k) (t : Hits (upside v y) i) :
    upside v y j = -upside v y k := by
  obtain ⟨z,q,g⟩ := m.left.gap i
  have a := m.left.ok _ p
  have b := m.left.ok _ q
  have neg := g.strict h.next b (equal m.left j k)
  have neg' := g.strict h.next.swap b (equal m.left k j)
  have le : 0 ≤ (y i).deg := by simpa [upside_hit.mp t] using m.split i
  have ge := nonnegative h s a le
  have e : (y k).deg = 0 := by unfold Hits at s; simp [s]
  refine matched m.right h.next.swap (mem_image_of_mem _ p) (mem_image_of_mem _ q)
    t (m.forward q g) ?_ ?_ <;> simp only [upside_deg] <;> omega

theorem product (m : Pairing F G S v) (h : Tri i j k)
    (p : y ∈ S) (s : Hits y k) (t : Hits (upside v y) i) :
    v j = v i * v k := by
  have b := m.high h p s t
  have a : y j = v i := Term.injective (by simp [m.low h p s t,upside_hit.mp t])
  have d := congrArg Term.deg b
  have e := congrArg Term.phase b
  unfold Hits at s
  simp only [Term.deg_neg,upside_deg,a,s,Term.deg_one] at d
  simp only [Term.phase_neg,upside_phase,a,s,Term.phase_one,neg_mul,
    one_mul,neg_neg] at e
  refine Term.ext (by rw [Term.deg_mul]; omega) ?_
  rw [Term.phase_mul]
  have r := (mul_inv_eq_iff_eq_mul₀ (v j).nz).mp e
  rw [r,mul_right_comm,inv_mul_cancel₀ (v k).nz,one_mul]

theorem different (m : Pairing F G S v) (s : Hits y k)
    (t : Hits (upside v y) i) : i ≠ k := by
  rintro rfl
  exact m.ne_one i (Term.injective (by
    have e := congrArg Term.pol ((upside_hit.mp t).symm.trans s)
    simpa using e))

theorem unique (m : Pairing F G S v) (p : y ∈ S) (q : z ∈ S)
    (b : Hits y k) (c : Hits z j) (s : Hits (upside v y) i) (t : Hits (upside v z) i) :
    k = j := by
  obtain ⟨w,r,h⟩ := m.left.gap i
  have n : upside v y ≠ upside v w := fun e => h.1 k ((upside_injective v e) ▸ b)
  have o := s.two_points (m.forward r h) t (m.right.ok _ (mem_image_of_mem _ p))
    (m.right.ok _ (mem_image_of_mem _ r)) (m.right.ok _ (mem_image_of_mem _ q)) n
    (m.right.diff i)
  rcases o with l | l
  · exact m.left.one_hit p b ((upside_injective v l) ▸ c)
  exact (h.1 j ((upside_injective v l) ▸ c)).elim

end Pairing

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
