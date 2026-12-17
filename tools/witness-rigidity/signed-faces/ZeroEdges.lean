import RegularFour

/-!
# Low evaluations at zero shift

Every low evaluation is an odd integer of absolute value one or three.
Flipping one sign always changes the value. In particular every edge
of the sign cube must be covered by some active low face.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev X := Point 4

structure Zero (S : Row) (a : Z → ℚ) : Prop extends Nine S a 0 where
  four : (top S).card = 4

def low (S : Row) (a : Z → ℚ) (x : X) := eval (lower S) id a x
abbrev OddVal (q : ℚ) := q = 1 ∨ q = -1 ∨ q = 3 ∨ q = -3

def flip (x : X) (i : I) := Function.update x i (!x i)

variable {S : Row} {a : Z → ℚ} {i j k : I} {x y : X} {z : Z}

theorem flip_at (x : X) (i : I) : flip x i i = !x i := Function.update_self ..
theorem flip_off (x : X) (e : j ≠ i) : flip x i j = x j := Function.update_of_ne e _ _

theorem flip_sign (x : X) (i : I) : parity (flip x i) = -parity x := by
  rw [parity,parity,Fin.prod_univ_succAbove _ i,Fin.prod_univ_succAbove (fun j => sign (x j)) i,
    flip_at,show sign (!x i) = -sign (x i) by cases x i <;> simp [sign],neg_mul]
  simp [flip]

theorem same_on_support (h : ∀ i ∈ supp z, x i = y i) : value z x = value z y := by
  unfold value face
  apply prod_congr rfl
  intro i _
  by_cases e : z i = 1
  · simp [e,Incidence.slope]
  simp [h i ((mem_supp z i).mpr e)]

theorem avoid (z : Z) (x : X) (d : z i ≠ 1) (v : x i ≠ readAt z i) : value z x = 0 := by
  refine clash_zero z x i d fun e => v ?_
  have p := congrFun (read_corner x) i
  exact p.symm.trans (congrArg (fun u : Letter => decide (u = 2)) e.symm)

theorem value_match (h : ∀ i ∈ supp z, x i = readAt z i) : value z x = 2^wt z := by
  rw [same_on_support h]
  have e (i : I) : 1 + s z i * sign (readAt z i) = if i ∈ supp z then 2 else 1 := by
    simp only [s,readAt,mem_supp]
    generalize z i = u
    fin_cases u <;> norm_num [sign,Incidence.slope,show (0 : Letter) ≠ 2 by decide,show (2 : Letter) ≠ 1 by decide,
      show (⟨2,by decide⟩ : Letter) = 2 by decide]
  unfold value face
  simp only [Function.comp_apply]
  change ∏ i, (1 + s z i * sign (readAt z i)) = _
  simp_rw [e]
  simpa only [filter_mem_eq_inter,univ_inter,prod_const,supp,wt] using
    (prod_filter (s := univ) (fun i => i ∈ supp z) (fun _ => (2 : ℚ))).symm

variable (h : Zero S a)
include h

theorem Zero.moderate : Mild S := by
  intro i u d e
  have := (h.eight e d).1
  have := h.four
  omega

theorem Zero.five : (lower S).card = 5 := by
  have := part S
  have := h.size
  have := h.four
  omega

theorem Zero.limit (i : I) : 1 ≤ (keep (lower S) i 1).card ∧ (keep (lower S) i 1).card ≤ 2 := by
  have r := active_count S i
  have := h.four
  rcases h.cases h.moderate i with e|e
  · unfold Tight at e; omega
  have := h.active e
  omega

theorem Zero.compute (x : X) : low S a x =
    if corner x ∈ top S then -3 * parity x else parity x := by
  have e := IdentityAt.exact h.expr x
  have r : eval (top S) id a x + low S a x = parity x := by
    rw [low,eval,eval,top,lower,sum_filter_add_sum_filter_not]
    exact e.trans (add_zero _)
  have f (z : Z) (m : z ∈ top S) :
      a z * value (id z) x = if z = corner x then 4 * parity x else 0 := by
    rw [id_eq,val_dense (mem_filter.mp m).2]
    split_ifs with b
    · subst z
      have q := (h.mild h.moderate).2 _ m
      change a (corner x) * parityOf (corner x) * 4 = 1 at q
      rw [show parityOf (corner x) = parity x from prod_congr rfl fun i _ => corner_sign x i] at q
      have v := congrArg (· * parity x) q
      rcases parity_cases x with t|t <;> rw [t] at v ⊢ <;> linarith
    simp
  rw [eval,sum_congr rfl f,sum_ite_eq'] at r
  split_ifs at r ⊢ <;> linarith

theorem Zero.odd (x : X) : OddVal (low S a x) := by
  rw [h.compute]
  rcases parity_cases x with e|e <;> rw [e] <;> split_ifs <;> norm_num [OddVal]

theorem Zero.change (x : X) (i : I) : low S a x ≠ low S a (flip x i) := by
  rw [h.compute,h.compute,flip_sign]
  rcases parity_cases x with e|e <;> rw [e] <;> split_ifs <;> norm_num

theorem Zero.cover (x : X) (i : I) :
    ∃ z ∈ keep (lower S) i 1, ∀ j, j ≠ i → z j ≠ 1 → x j = readAt z j := by
  by_contra v
  apply h.change x i
  unfold low eval
  apply sum_congr rfl
  intro z m
  by_cases p : z i = 1
  · congr 1
    apply same_on_support (z := z)
    intro k t
    exact (flip_off x (show k ≠ i from fun e => (mem_supp _ _).mp t (e.symm ▸ p))).symm
  have r : ¬∀ j, j ≠ i → z j ≠ 1 → x j = readAt z j :=
    fun e => v ⟨z,mem_filter.mpr ⟨m,p⟩,e⟩
  push Not at r
  obtain ⟨j,n,d,w⟩ := r
  rw [id_eq,avoid z x d w,avoid z (flip x i) d (by rw [flip_off _ n]; exact w)]

end SignedFaces.Cube
