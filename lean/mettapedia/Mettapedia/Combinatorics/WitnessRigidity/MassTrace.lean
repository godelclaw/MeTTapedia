import Mettapedia.Combinatorics.WitnessRigidity.MassOrder
import Mettapedia.Combinatorics.WitnessRigidity.JetMean

/-!
# How much additional order can a block create?

The bound holds pointwise in the old variables, including at the
zeros of the residual polynomial.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {n k : ℕ}

theorem one {p : Test (n+1)} (a : p ≠ 0) (x : Point n) :
    ∃ b : F → ℕ, (∑ i, b i) ≤ head p ∧
      ∀ i, ord p (Fin.cons i x) ≤ ord (lead p) x + b i := by
  obtain ⟨d,c,e⟩ := least (leading a) x
  let r := line p x d
  have z : r ≠ 0 := by
    have q : r.coeff (head p) ≠ 0 := by
      rw [show r = line p x d by rfl,line,extract_coeff,Polynomial.coeff_map]; exact c
    intro g; simp [g] at q
  refine ⟨fun i => Polynomial.rootMultiplicity i r,?_,?_⟩
  · have v := Multiset.sum_count_eq_card (s := univ) (m := r.roots) (by simp)
    simp_rw [Polynomial.count_roots] at v
    exact v.le.trans ((Polynomial.card_roots' _).trans (line_degree p x d))
  intro i
  have h := root_term _ z i
  unfold r at h
  rw [line_term] at h
  have u := order a _ _ h
  rw [show Finsupp.degree (d.cons _) = _ + Finsupp.degree d from
    Finsupp.sum_cons _ d (Polynomial.rootMultiplicity i r),e,add_comm (Polynomial.rootMultiplicity i r)] at u
  exact u

theorem residual {p : Test (n+k)} (z : p ≠ 0) :
    ∃ (q : Test n) (s : ℕ), q ≠ 0 ∧ q.totalDegree + s ≤ p.totalDegree ∧
      ∀ x : Point n, ∃ b : Point k → ℕ, 3 * (∑ t, b t) ≤ 3^k * s ∧
        ∀ t, ord p (join x t) ≤ ord q x + b t := by
  induction k with
  | zero =>
    exact ⟨p,0,z,le_rfl,fun x => ⟨fun _ => 0,by simp,fun _ => le_rfl⟩⟩
  | succ k ih =>
    obtain ⟨q,s,a,u,v⟩ := ih (leading z)
    refine ⟨q,s + head p,a,?_,?_⟩
    · have h := degree_le z
      omega
    intro x
    obtain ⟨b,t,m⟩ := v x
    choose l r g using fun w : Point k => one z (join x w)
    let f : Point (k+1) → ℕ := fun w => b (Fin.tail w) + l (Fin.tail w) (w 0)
    refine ⟨f,?_,?_⟩
    · rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => F) f,
        Fintype.sum_prod_type_right]
      have h : ∀ w : Point k, (∑ i : F, f (Fin.cons i w)) ≤ 3 * b w + head p := by
        intro w
        simp only [f,Fin.tail_cons,Fin.cons_zero,sum_add_distrib,sum_const,card_univ,
          size,smul_eq_mul]
        exact Nat.add_le_add_left (r w) _
      have j := sum_le_sum (s := univ) (fun w _ => h w)
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,
        show Fintype.card (Point k) = 3^k by simp [Point]] at j
      refine (Nat.mul_le_mul_left 3 j).trans ?_
      rw [pow_succ]
      nlinarith
    intro w
    rw [join]
    exact (g _ _).trans (by unfold f; have j := m (Fin.tail w); omega)

end Mettapedia.Combinatorics.WitnessRigidity.Mass
