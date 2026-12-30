import MettapediaFourColor.HexTurnCutRank

/-!
# Integrating one system of opposite comparisons
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}

abbrev Marks (I : Type) := I × Fin 3

/-- At position k take the difference on the edge opposite k. -/
def opposite (a : I → Fin 3 → A) : (A → F2) →ₗ[F2] (Marks I → F2) where
  toFun x m := eval a x m.1 (step m.2)
  map_add' x y := by
    funext m
    simp only [eval,gap,Function.comp_apply,Pi.add_apply]
    abel
  map_smul' t x := by
    funext m
    simp [eval,gap,mul_add]

/-- Row and column parity, tested against arbitrary weights. -/
def incidence (b : I → Fin 3 → B) : (I ⊕ B → F2) →ₗ[F2] (Marks I → F2) where
  toFun y m := y (.inl m.1) + y (.inr (b m.1 m.2))
  map_add' x y := by
    funext m
    simp only [Pi.add_apply]
    abel
  map_smul' t x := by
    funext m
    simp [mul_add]

theorem uniform (link : Tied a) (x : A → F2)
    (same : ∀ i j, x (a i j) = x (a i (step j))) :
    ∀ u v, x u = x v :=
  fun u v => link (fun r => x u = x r) (fun i j h => h.trans (same i j)) u v rfl

theorem corner_constant (link : Tied a) (x : A → F2) (z : opposite a x = 0) :
    ∀ u v, x u = x v := by
  apply uniform link x
  intro i j
  have e : eval a x i (step (step (step j))) = 0 :=
    congrFun z (i,step (step j))
  rw [(by decide : ∀ k, step (step (step k)) = k) j] at e
  exact add_right_cancel (e.trans (zmod2_add_self _).symm)

theorem weight_constant (link : Tied b) (y : I ⊕ B → F2) (z : incidence b y = 0) :
    ∀ u v, y u = y v := by
  have eq (i j) : y (.inl i) = y (.inr (b i j)) := by
    have e : y (.inl i) + y (.inr (b i j)) = 0 := congrFun z (i,j)
    exact add_right_cancel (e.trans (zmod2_add_self _).symm)
  have both : ∀ u v, y (.inr u) = y (.inr v) :=
    uniform link (y ∘ Sum.inr) (fun i j => (eq i j).symm.trans (eq i (step j)))
  rintro (i|u) (j|v)
  · exact (eq i 0).trans ((both _ _).trans (eq j 0).symm)
  · exact (eq i 0).trans (both _ _)
  · exact (both _ _).trans (eq j 0).symm
  exact both _ _

variable [Fintype I]

theorem opposite_zero (p : Closed a b) (x : A → F2) (y : I ⊕ B → F2) :
    opposite a x ⬝ᵥ incidence b y = 0 := by
  have row : ∀ (u v : Fin 3 → F2) (z : F2),
      ∑ k, gap u (step k) * (z + v k) = rimSum (· * ·) u v := by
    intro u v z
    rw [Fin.sum_univ_three]
    change (u 1 + u 2) * (z + v 0) + (u 2 + u 0) * (z + v 1) +
      (u 0 + u 1) * (z + v 2) = _
    simp only [rimSum,add_mul,mul_add]
    abel_nf
    simp
  rw [dotProduct,Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (p (fun r s => x r * y (.inr s)))
  exact row (x ∘ a i) (y ∘ Sum.inr ∘ b i) (y (.inl i))

variable [Fintype A] [Fintype B]

/-- The two palettes may have different sizes. -/
structure Sheet (a : I → Fin 3 → A) (b : I → Fin 3 → B) : Prop where
  closed : Closed a b
  first : Tied a
  second : Tied b
  count : 2 * Fintype.card I + 2 ≤ Fintype.card A + Fintype.card B

theorem Sheet.lift (sheet : Sheet a b) (r : Marks I → F2)
    (ok : ∀ y, r ⬝ᵥ incidence b y = 0) : ∃ f, opposite a f = r := by
  refine realize (opposite a) (incidence b) (corner_constant sheet.first)
    (weight_constant sheet.second) ?_ (opposite_zero sheet.closed) _ ok
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
  have := sheet.count
  omega

end
end FourColor.HexTurn.Net
