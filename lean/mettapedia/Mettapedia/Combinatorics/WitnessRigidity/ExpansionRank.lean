import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mettapedia.Combinatorics.WitnessRigidity.RectangularTests

/-!
# A rank lower bound for signed expansions

If the complement of the indicator is nonsingular on a product
test, an expansion needs at least the matrix size minus one terms.
The minus one pays for the constant table.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P : D.Out → Prop} {a : Bool} {i j k : ℕ}
  {X Y : Type} {f : X → X → D.Out} {g : Y → Y → E.Out}
variable {K : Type*} [Field K] [Fintype X] [Fintype Y]

def Independent (K : Type*) [Field K] (m : X → X → Prop) : Prop :=
  ∀ c : X → K, (∀ y, ∑ x, c x * flag K (m x y) = 0) → ∀ x, c x = 0

variable {m : X → X → Prop} {n : Y → Y → Prop}

theorem Independent.prod (h : Independent K m) (k : Independent K n) :
    Independent K (fun x y : X × Y => m x.1 y.1 ∧ n x.2 y.2) := by
  intro c e
  have p (v : Y) (i : X) : ∑ j, c (i,j) * flag K (n j v) = 0 := by
    refine h (fun u => ∑ j, c (u,j) * flag K (n j v)) ?_ i
    intro w
    have := e (w,v)
    rw [Fintype.sum_prod_type] at this
    refine Eq.trans (sum_congr rfl fun x _ => ?_) this
    rw [sum_mul]
    apply sum_congr rfl
    intro y _
    dsimp only
    rw [flag_and]
    ring
  rintro ⟨i,j⟩
  exact k (fun y => c (i,y)) (fun v => p v i) j

theorem Independent.rank {J : Type} [Fintype J] (h : Independent K m)
    (l r : X → J → K) (e : ∀ x y, flag K (m x y) = ∑ j, l x j * r y j) :
    Fintype.card X ≤ Fintype.card J := by
  have hi : LinearIndependent K l := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => h c ?_
    intro y
    calc
      _ = ∑ x, c x * ∑ j, l x j * r y j := by simp_rw [e]
      _ = ∑ j, (∑ x, c x • l x) j * r y j := by
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]
      _ = 0 := by rw [hc]; simp
  simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank

theorem flag_not (K : Type*) [Field K] (p : Prop) :
    flag K (¬p) = 1 - flag K p := by by_cases h : p <;> simp [flag,h]

theorem Cross.lower (h : D.Cross f) (z : Independent K (fun x y => ¬P (f x y)))
    (e : D.Expansion K (fun w => flag K (P w)) k) : Fintype.card X - 1 ≤ k := by
  obtain ⟨I,t,S,c,v,q,u⟩ := e
  choose l r hr using fun i => h.separate (q i)
  let L (x : X) : Unit ⊕ I → K := Sum.elim (fun _ => 1) fun i => -c i * flag K (l i x)
  let R (y : X) : Unit ⊕ I → K := Sum.elim (fun _ => 1) fun i => flag K (r i y)
  have g : Fintype.card X ≤ Fintype.card (Unit ⊕ I) := by
    apply z.rank L R
    intro x y
    dsimp only at u
    rw [flag_not,u,Fintype.sum_sum_type]
    simp only [L,R,Sum.elim_inl,Sum.elim_inr,one_mul,sum_const,card_univ,
      Fintype.card_unit,one_smul,hr,flag_and,neg_mul,mul_assoc,sum_neg_distrib,sub_eq_add_neg]
  rw [Fintype.card_sum,Fintype.card_unit] at g
  omega

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
