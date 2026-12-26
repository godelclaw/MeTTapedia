import Mettapedia.Combinatorics.WitnessRigidity.LaurentTransfer
import Mathlib.Tactic.FinCases

/-!
# Three lines suffice in rank three

With two leading coefficients of each sign we keep the two
equality lines through one positive index. The part outside
these lines is a union of at most two rays. Their span supplies
the third class. Projection to the four chosen columns is used
only when they span the full column space.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix

variable {Γ I J R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Split
variable [Fintype I] {c : I → Pol Γ} {a b s t : I}

theorem residual (h : Split c a b s t) (law : Law c) {w : I → Γ}
    (sol : Solves c w) (ns : w a ≠ w s) (nt : w a ≠ w t) :
    w b = w s ∨ w b = w t := by
  obtain ⟨i,j,p,n,e⟩ := law.cross sol
  have pi : i = a ∨ i = b := by
    have := h.all i
    have l := distinct p h.ns
    have r := distinct p h.nt
    tauto
  have nj : j = s ∨ j = t := by
    have := h.all j
    have l := (distinct h.pa n).symm
    have r := (distinct h.pb n).symm
    tauto
  rcases pi with rfl | rfl <;> rcases nj with rfl | rfl <;> tauto

end Split

variable [Finite R] [Fintype J] {u : R → J → Γ} {pick : I → J} {shift : I → Γ}

omit [Finite R] [Fintype J] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem same_direction {r q : R} {b : I}
    (eq : ∀ i, observe u pick shift r i - observe u pick shift r b =
      observe u pick shift q i - observe u pick shift q b) :
    ∃ z : Frac Γ, ((matrix u).submatrix id pick).row r =
      z • ((matrix u).submatrix id pick).row q := by
  refine ⟨term (u r (pick b) - u q (pick b)), funext fun i => term_ratio ?_⟩
  have e := eq i
  unfold observe at e
  rw [add_sub_add_comm, add_sub_add_comm (u q (pick i))] at e
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (sub_eq_sub_iff_add_eq_add.mp (add_right_cancel e)).trans (add_comm _ _)

variable [Fintype I] {c : I → Pol Γ} {a b s t : I}

theorem leftovers (span : ((matrix u).submatrix id pick).rank = (matrix u).rank)
    (h : Split c a b s t) (law : Law c)
    (sol : ∀ r, Solves c (observe u pick shift r)) :
    height (matrix u) {r | observe u pick shift r a ≠ observe u pick shift r s ∧
        observe u pick shift r a ≠ observe u pick shift r t} ≤ 2 := by
  classical
  rw [spanning span]
  let w := observe u pick shift
  let S := {r | w r a ≠ w r s ∧ w r a ≠ w r t}
  let tag (r : S) := decide (w r b = w r t)
  refine (ray_bound S tag ?_).trans (by decide)
  intro x y e
  have ex := h.residual law (sol x) x.property.1 x.property.2
  have ey := h.residual law (sol y) y.property.1 y.property.2
  have iff : w x b = w x t ↔ w y b = w y t := by simpa [tag] using e
  by_cases xt : w x b = w x t
  · exact same_direction (h.outside law (sol x) (sol y) x.property.1 y.property.1 xt (iff.mp xt))
  · exact same_direction (h.swap.outside law (sol x) (sol y) x.property.2 y.property.2
      (ex.resolve_right xt) (ey.resolve_right (mt iff.mpr xt)))

theorem three_lines (rank : (matrix u).rank = 3) (distinct : Distinct (matrix u) pick)
    (span : ((matrix u).submatrix id pick).rank = (matrix u).rank)
    (h : Split c a b s t) (law : Law c)
    (sol : ∀ r, Solves c (observe u pick shift r)) :
    Partition (matrix u) 2 3 := by
  let w := observe u pick shift
  let groups : Fin 3 → Set R :=
    ![{r | w r a = w r s}, {r | w r a = w r t}, {r | w r a ≠ w r s ∧ w r a ≠ w r t}]
  refine partition_of_cover groups ?_ ?_ (by decide)
  · intro r
    by_cases hs : w r a = w r s
    · exact ⟨0,hs⟩
    by_cases ht : w r a = w r t
    · exact ⟨1,ht⟩
    exact ⟨2,hs,ht⟩
  · intro i
    fin_cases i
    · have low := drop (a := shift) (S := groups 0)
        distinct (Split.distinct h.pa h.ns) (fun _ q => q)
      exact Nat.le_of_lt_succ (low.trans_eq rank)
    · have low := drop (a := shift) (S := groups 1)
        distinct (Split.distinct h.pa h.nt) (fun _ q => q)
      exact Nat.le_of_lt_succ (low.trans_eq rank)
    · exact leftovers span h law sol

theorem rank_three (rank : (matrix u).rank = 3)
    (extra : ∃ f : Fin 4 → J, Distinct (matrix u) f) :
    Partition (matrix u) 2 3 := by
  obtain ⟨f, distinct⟩ := extra
  have low := rank_submatrix_le (matrix u) (id : R → R) f
  rcases low.eq_or_lt with full | short
  · obtain ⟨c,shift,law,sol⟩ := relation (fun r i => u r (f i))
      (show ((matrix u).submatrix id f).rank < Fintype.card (Fin 4) by
        rw [full,rank]; decide)
    rcases four (I := Fin 4) (by decide) c with room | ⟨a,b,s,t,h⟩
    · exact tied_partition (a := shift) distinct law sol rank.le room
    · exact three_lines (shift := shift) rank distinct full h law sol
  · let e : Fin 3 → Fin 4 := Fin.castSucc
    have sep : Distinct (matrix u) (f ∘ e) :=
      fun i j ne => distinct _ _ (Fin.castSucc_injective _ |>.ne ne)
    refine from_selection sep ?_ rank.le (by decide)
    have sub := rank_submatrix_le ((matrix u).submatrix id f) (id : R → R) e
    exact sub.trans_lt (short.trans_eq (rank.trans (Fintype.card_fin 3).symm))

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
