import Mettapedia.Combinatorics.WitnessRigidity.PaletteThree

/-!
# A degree proof of the Jamison and Brouwer–Schrijver blocking bound
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

open Observation

def zeroTrit (x : F) : F := if x = 0 then 1 else 0

theorem zero_detect : Detects ({id} : Set (F → F)) zeroTrit 2 := by
  refine ⟨fun _ => 1,?_,by decide⟩
  intro n hn u h
  have g : u = fun _ => id := funext fun i => h i
  rw [g]
  interval_cases n
  · simp only [Fin.prod_univ_zero]
    decide
  · simp only [Fin.prod_univ_one]
    decide

theorem detect_point {B : Type*} [Fintype B] [DecidableEq B] :
    Detects (localReads (X := fun _ : B => F) (fun _ => {id}))
      (fun x : Vec B => if x = 0 then (1:F) else 0) (Fintype.card B * 2) := by
  have e : tensor (X := fun _ : B => F) (fun _ => zeroTrit) =
      fun x : Vec B => if x = 0 then (1:F) else 0 := by
    funext x
    unfold tensor
    by_cases n : x = 0
    · simp [n,zeroTrit]
    obtain ⟨i,u⟩ := Function.ne_iff.mp n
    rw [prod_eq_zero (mem_univ i) (show zeroTrit (x i) = 0 by simpa [zeroTrit] using u)]
    simp [n]
  have k := Detects.tensor_lower (X := fun _ : B => F) (V := fun _ => {id})
    (f := fun _ => zeroTrit) (d := fun _ => 2) (fun _ => zero_detect)
  rw [e] at k
  simpa using k

variable {Y : Type*} [AddCommGroup Y] [Module F Y] {A B : Set Y}

theorem dual_coords [DecidableEq B] (l : LinearIndependent F (fun b : B => b.1)) :
    ∃ U : Y →ₗ[F] Vec B, ∀ b : B, U b.1 = Pi.single b 1 := by
  let W := Submodule.span F (Set.range (fun b : B => b.1))
  let p : W →ₗ[F] Vec B := (Finsupp.lcoeFun : (B →₀ F) →ₗ[F] Vec B).comp l.repr
  obtain ⟨L,e⟩ := p.exists_extend
  refine ⟨L,fun b => ?_⟩
  let y : W := ⟨b.1,Submodule.subset_span (Set.mem_range_self (f := Subtype.val) b)⟩
  have t : L b.1 = p y := LinearMap.congr_fun e y
  rw [t]
  ext i
  change l.repr y i = _
  rw [l.repr_eq_single b y rfl]
  simp [Pi.single_apply,Finsupp.single_apply,eq_comm]

/-- Restrict the dual polynomial to a family of independent coordinates.
This also works if the set is embedded in a larger space. -/
theorem blocking (f : A.Finite) (b : Blocks A) (z : 0 ∈ A)
    (s : B ⊆ A) (l : LinearIndependent F (fun b : B => b.1)) : B.ncard * 2 + 1 ≤ A.ncard := by
  classical
  let : Fintype B := (f.subset s).fintype
  let : Fintype A := f.fintype
  obtain ⟨U,u⟩ := dual_coords l
  let r (t : Vec B) (y : Y) := ∑ i, t i * U y i
  let V := localReads (X := fun _ : B => F) (fun _ => ({id} : Set (F → F)))
  let E := A.toFinset.erase 0
  have live {t : Vec B} (n : t ≠ 0) : ∃ y ∈ E, r t y = 1 := by
    obtain ⟨i,k⟩ := Function.ne_iff.mp n
    have a : Varies A (r t) := ⟨_,s i.2,0,z,by simpa [r,u,Pi.single_apply] using k⟩
    have g : LinearPlus (r t) := by
      intro x y
      simp [r,mul_add,sum_add_distrib]
    obtain ⟨x,h,d⟩ := b _ g a 1
    exact ⟨x,mem_erase.mpr ⟨fun e => by simp [e,r] at d,Set.mem_toFinset.mpr h⟩,d⟩
  have cost (y : Y) : (fun t => 1-r t y) ∈ power V 1 := by
    have g : (fun t => r t y) ∈ power V 1 := by
      apply Observation.sum
      intro i _
      simp_rw [mul_comm _ (U y i)]
      exact (power V 1).smul_mem _ (observe (show (fun t : Vec B => t i) ∈ V from
        ⟨i,id,rfl,rfl⟩))
    exact (power V 1).sub_mem (constant 1) g
  have top := product E (fun y t => 1-r t y) (fun _ => 1) (fun y _ => cost y)
  have e : (fun t => ∏ y ∈ E, (1-r t y)) =
      (fun t : Vec B => if t = 0 then (1:F) else 0) := by
    funext t
    by_cases n : t = 0
    · simp [n,r]
    obtain ⟨y,h,g⟩ := live n
    rw [prod_eq_zero h (by rw [g,sub_self])]
    simp [n]
  rw [sum_const_nat (fun _ _ => rfl),mul_one,e] at top
  have m := detect_point.lower top
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,Set.ncard_eq_toFinset_card']
  exact (Nat.add_le_add_right m 1).trans_eq
    (card_erase_add_one (Set.mem_toFinset.mpr z))

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
