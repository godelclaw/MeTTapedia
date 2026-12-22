import Mettapedia.Combinatorics.WitnessRigidity.JetTail

/-!
# Summing over a block of new inputs

The residual test is chosen before the weights are specified. Its
degree plus the degree charged to the block is at most the original
total degree.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial
open scoped Classical

variable {n k : ℕ}

def join (x : Point n) : {k : ℕ} → Point k → Point (n+k)
  | 0, _ => x
  | k+1, t => Fin.cons (t 0) (join x (k := k) (Fin.tail t))

theorem join_cons (x : Point n) (i : F) (t : Point k) :
    join x (k := k+1) (Fin.cons i t) = Fin.cons i (join x t) := by
  simp [join]

theorem sum_cons (w : Point (k+1) → ℚ) :
    ∑ t, w t = ∑ t : Point k, ∑ i : F, w (Fin.cons i t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => F) w, Fintype.sum_prod_type_right]
  rfl

theorem single {p : Test (n+1)} {w : Point (n+1) → ℚ} (h : Pays p w) :
    Pays (lead p) (fun x => (∑ i : F, w (Fin.cons i x)) / (3 * rate (head p))) := by
  intro x d a
  refine (le_div_iff₀ (mul_pos (by norm_num) (rate_pos _))).mpr ?_
  have t := tail_bound p x id (fun i => w (Fin.cons i x)) (fun i => h _) a
  simpa only [image_id,card_univ,size,Nat.cast_ofNat,id_eq] using t

theorem block {p : Test (n+k)} (z : p ≠ 0) :
    ∃ (q : Test n) (s : ℕ), q ≠ 0 ∧ q.totalDegree + s ≤ p.totalDegree ∧
      ∀ w : Point (n+k) → ℚ, Pays p w →
        Pays q (fun x => (∑ t : Point k, w (join x t)) / (3^k * rate s)) := by
  induction k with
  | zero =>
    refine ⟨p,0,z,le_rfl,?_⟩
    intro w h
    simpa [join,rate] using h
  | succ k ih =>
    obtain ⟨q,s,a,b,c⟩ := ih (leading z)
    refine ⟨q,s + head p,a,?_,?_⟩
    · have h := degree_le z
      omega
    intro w h
    have t := c _ (single h)
    intro x d v
    specialize t x d v
    dsimp only at t ⊢
    rw [sum_cons (k := k) (fun u => w (join x u))]
    simp_rw [join_cons]
    simp_rw [div_eq_mul_inv] at t
    rw [← sum_mul] at t
    rw [div_eq_mul_inv,rate_add,pow_succ]
    convert t using 1
    ring

end Mettapedia.Combinatorics.WitnessRigidity.Jet
