import MettapediaFourColor.HexTurnNetShades

/-!
# An equation on one palette is an available edit on the other
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}

def reverseSide (e : Side I) : Side I :=
  (e.1,if e.2.2 then step (step e.2.1) else step e.2.1,!e.2.2)

theorem reverse_twice (e : Side I) : reverseSide (reverseSide e) = e := by
  rcases e with ⟨i,k,d⟩
  cases d <;> simp [reverseSide,(by decide : ∀ t, step (step (step t)) = t)]

theorem reverse_edge (e : Side I) :
    edge a b (reverseSide e) = (edge b a e).swap := by
  rcases e with ⟨i,k,d⟩
  cases d <;> simp [reverseSide,edge,(by decide : ∀ t, step (step (step t)) = t)]

theorem reflect (p : Paired a b) : Paired b a := by
  obtain ⟨f,h⟩ := p
  refine ⟨fun e => reverseSide (f (reverseSide e)),fun e => ⟨?_,?_,?_⟩⟩
  · dsimp only
    rw [reverse_twice,(h _).1,reverse_twice]
  · intro eq
    have := congrArg reverseSide eq
    rw [reverse_twice] at this
    exact (h _).2.1 this
  rw [reverse_edge,(h _).2.2,reverse_edge,Prod.swap_swap]

def selected (a : I → Fin 3 → A) (k : I → Fin 3) : (A → F2) →ₗ[F2] (I → F2) where
  toFun x i := eval a x i (k i)
  map_add' x y := by
    funext i
    simp only [eval,gap,Function.comp_apply,Pi.add_apply]
    abel
  map_smul' t x := by
    funext i
    simp [eval,gap,mul_add]

/-- A selected comparison has two endpoints. -/
def ends (k : I → Fin 3) (r : I → F2) (m : Marks I) : F2 :=
  if m.2 = k m.1 ∨ m.2 = step (k m.1) then r m.1 else 0

variable [Fintype I]

theorem ends_zero (k : I → Fin 3) (r : I → F2)
    (ann : ∀ x, r ⬝ᵥ selected a k x = 0)
    (y : I ⊕ A → F2) : ends k r ⬝ᵥ incidence a y = 0 := by
  have v : ∀ (t : Fin 3) (w z : F2) (f : Fin 3 → F2),
      ∑ j, (if j = t ∨ j = step t then w else 0) * (z + f j) = w * gap f t := by
    intro t w z f
    fin_cases t <;> rw [Fin.sum_univ_three] <;> simp [step,gap,mul_add] <;> abel_nf <;> simp
  rw [dotProduct,Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (ann (y ∘ Sum.inr))
  exact v (k i) (r i) (y (.inl i)) (y ∘ Sum.inr ∘ a i)

variable [Fintype A] [Fintype B]

theorem Sheet.reverse (s : Sheet a b) : Sheet b a := by
  refine ⟨?_,s.second,s.first,s.count.trans_eq (add_comm _ _)⟩
  intro f
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (s.closed (fun x y => f y x))
  unfold rimSum
  abel

/-- Either change just the specified comparison on A, or change
every other comparison at that site on B while preserving all
selected comparisons on B. -/
theorem Sheet.edit (s : Sheet a b) (k : I → Fin 3) (i : I) :
    (∃ x, eval a x i (k i) = 1 ∧ ∀ j, j ≠ i → eval a x j (k j) = 0) ∨
    (∃ y, (∀ t, t ≠ k i → eval b y i t = 1) ∧ ∀ j, eval b y j (k j) = 0) := by
  rcases alternative (selected a k) i with h|⟨r,live,ann⟩
  · exact .inl h
  obtain ⟨y,eq⟩ := s.reverse.lift _ (ends_zero k r ann)
  have read (j t) : eval b y j t =
      if step (step t) = k j ∨ step (step t) = step (k j) then r j else 0 := by
    have e : eval b y j (step (step (step t))) = _ := congrFun eq (j,step (step t))
    rw [(by decide : ∀ q, step (step (step q)) = q) t] at e
    exact e
  right
  refine ⟨y,fun t ne => ?_,fun j => ?_⟩
  · rw [read,live]
    exact ite_eq_left ((by decide : ∀ t u, t ≠ u →
      step (step t) = u ∨ step (step t) = step u) t (k i) ne)
  rw [read]
  exact ite_eq_right ((by decide : ∀ u, ¬(step (step u) = u ∨ step (step u) = step u)) _)

end
end FourColor.HexTurn.Net
