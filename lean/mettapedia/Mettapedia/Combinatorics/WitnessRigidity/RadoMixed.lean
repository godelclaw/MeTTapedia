import Mettapedia.Combinatorics.WitnessRigidity.RadoBox

/-!
# Exact interpolation costs for sign words and free trits
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module Locus
variable {I U : Type*}

def flip (u v : Cube I) : Equiv.Perm (Cube I) where
  toFun x i := if u i = v i then x i else !(x i)
  invFun x i := if u i = v i then x i else !(x i)
  left_inv x := by funext i; by_cases h : u i = v i <;> simp [h]
  right_inv x := by funext i; by_cases h : u i = v i <;> simp [h]

theorem flip_apply (u v : Cube I) : flip u v u = v := by
  funext i
  exact (by decide : ∀ a b : Bool, (if a = b then a else !a) = b) (u i) (v i)

theorem flip_sign (u v x : Cube I) (i : I) :
    sign (flip u v x) i = (if u i = v i then 1 else -1) * sign x i := by
  by_cases a : u i = v i <;> cases b : x i <;> simp [sign,flip,a,b]

theorem sign_inj : Function.Injective (sign (I := I)) := by
  intro x y e
  funext i
  exact (by decide : ∀ u v : Bool,
    (if u then (1:F) else -1) = (if v then (1:F) else -1) → u = v) _ _ (congrFun e i)

def coords (x : Cube I × Vec U) : Vec (I ⊕ U) := Sum.elim (sign x.1) x.2

def reflect (u v : Vec U) : Equiv.Perm (Vec U) where
  toFun w := u + v - w
  invFun w := u + v - w
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

variable [Fintype I] [DecidableEq I]

theorem signs : Complete (sign (I := I)) (Bit I) where
  grid := sign_grid
  inj := sign_inj
  card := by simp [Index,Cube,Bit,Fintype.card_pi]
  move u v := by
    refine ⟨flip u v,flip_apply u v,fun i =>
      ⟨(if u i = v i then (1:F) else -1) • LinearMap.proj i,0,fun x => ?_⟩⟩
    rw [add_zero]
    exact flip_sign _ _ _ _

theorem sign_cost (d n : ℕ) :
    (∃ c : Cube I → Fin n, Interpolates (fun _ => space sign (Bit I) d) c) ↔
      2^Fintype.card I ≤ n * ∑ k ∈ range (d+1), (Fintype.card I).choose k := by
  rw [signs.uniform,binary_cost]
  simp [Cube]

variable [Fintype U] [DecidableEq U]

theorem box : Complete (coords (I := I) (U := U)) (mixed I U) where
  grid := by
    rintro (i|u) a
    · obtain ⟨t,l,r⟩ := sign_grid i a
      exact ⟨t,l,fun x => r x.1⟩
    obtain ⟨t,l,r⟩ := (by decide : ∀ a : Fin 3, ∃ t : Fin 3, t.val ≤ a.val + 1 ∧
      ∀ x : F, x^t.val = x^a.val * x) a
    exact ⟨t,l,fun x => r (x.2 u)⟩
  inj := fun _ _ e => Prod.ext (sign_inj (funext fun i => congrFun e (.inl i)))
    (funext fun u => congrFun e (.inr u))
  card := by
    unfold Index
    rw [Fintype.card_pi]
    simp [Cube,Vec,mixed,Fintype.prod_sum_type,
      F,ZMod.card]
    change (∏ _ : I, Fintype.card (Fin 2)) * (∏ _ : U, Fintype.card (Fin 3)) = _
    simp
  move x y := by
    let e := (flip x.1 y.1).prodCongr (reflect x.2 y.2)
    refine ⟨e,Prod.ext (flip_apply _ _) (add_sub_cancel_left _ _),?_⟩
    rintro (i|u)
    · refine ⟨(if x.1 i = y.1 i then (1:F) else -1) • LinearMap.proj (.inl i),0,fun z => ?_⟩
      rw [add_zero]
      exact flip_sign x.1 y.1 z.1 i
    refine ⟨-LinearMap.proj (.inr u),x.2 u + y.2 u,fun z => ?_⟩
    change x.2 u + y.2 u - z.2 u = -z.2 u + (x.2 u + y.2 u)
    rw [sub_eq_add_neg,add_comm]

end Mettapedia.Combinatorics.WitnessRigidity.Rado
