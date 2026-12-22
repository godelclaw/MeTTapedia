import Mettapedia.Combinatorics.WitnessRigidity.TensorTranslate

/-!
# Eliminate a block while retaining a polynomial on each fibre
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

theorem top {p : Test n} (a : p ≠ 0) :
    ∃ d : Power n, p.coeff d ≠ 0 ∧ p.totalDegree = Finsupp.degree d := by
  obtain ⟨d,h,c⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr a)
    (fun d => Finsupp.degree d)
  exact ⟨d,mem_support_iff.mp h,c⟩

theorem allowance {p : Test (n+k)} {e : Power k}
    (a : (columns n k p).coeff e ≠ 0) :
    ((columns n k p).coeff e).totalDegree + Finsupp.degree e ≤ p.totalDegree := by
  obtain ⟨d,u,l⟩ := top a
  rw [entry] at u
  rw [l,add_comm,← degrees]
  exact le_totalDegree (mem_support_iff.mpr u)

def sectionAt (p : Test (n+k)) (x : Point n) (d : Power n) : Test k :=
  row d (MvPolynomial.map (shift x) (columns n k p))

theorem section_coeff (p : Test (n+k)) (x : Point n) (d : Power n) (e : Power k) :
    (sectionAt p x d).coeff e = (shift x ((columns n k p).coeff e)).coeff d := by
  rw [sectionAt,row_coeff,coeff_map]

theorem section_term (p : Test (n+k)) (x : Point n) (d : Power n) (t : Point k)
    (e : Power k) :
    (shift t (sectionAt p x d)).coeff e = (shift (join x t) p).coeff (together e d) := by
  rw [sectionAt,← row_twist,← translate,row_coeff,entry]

theorem retain {p : Test (n+k)} (z : p ≠ 0) :
    ∃ (q : Test n) (s : ℕ), q ≠ 0 ∧ q.totalDegree + s ≤ p.totalDegree ∧
      ∀ x : Point n, ∃ r : Test k, r ≠ 0 ∧ r.totalDegree ≤ s ∧
        ∀ t, ord p (join x t) ≤ ord q x + ord r t := by
  have v := support_nonempty.mpr ((map_ne_zero_iff _ (columns n k).injective).mpr z)
  obtain ⟨e,b,h⟩ := exists_max_image _ Finsupp.degree v
  let q := (columns n k p).coeff e
  have u : q ≠ 0 := mem_support_iff.mp b
  refine ⟨q,Finsupp.degree e,u,allowance u,fun x => ?_⟩
  obtain ⟨d,a,l⟩ := least u x
  let r : Test k := sectionAt p x d
  have c : r ≠ 0 := by
    have m : r.coeff e ≠ 0 := by rw [show r = sectionAt p x d from rfl,section_coeff]; exact a
    intro w
    simp [w] at m
  refine ⟨r,c,?_,fun t => ?_⟩
  · obtain ⟨j,w,g⟩ := top c
    rw [g]
    apply h j
    apply mem_support_iff.mpr
    intro y
    rw [show r = sectionAt p x d from rfl,section_coeff,y,map_zero] at w
    simp at w
  · obtain ⟨j,w,g⟩ := least c t
    rw [show r = sectionAt p x d from rfl,section_term] at w
    have i := order z _ _ w
    rw [degrees,g,l,add_comm (ord r t)] at i
    exact i

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
