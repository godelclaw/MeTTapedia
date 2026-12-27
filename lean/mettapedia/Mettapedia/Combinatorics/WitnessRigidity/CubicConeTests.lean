import Mettapedia.Combinatorics.WitnessRigidity.CubicConePlane

/-!
# Interpolation of two zeros and the bound on the number of heights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

variable {I V : Type*} [AddCommGroup V] [Module ℚ V]
variable {s : V} {x : I → V} {h g : Dual ℚ V} {i j : I}

def test (s : V) (x : I → V) (f : I → ℚ) :=
  ∃ g : Dual ℚ V, g s = 1 ∧ ∀ i, f i = g (x i)

theorem shift (one : h s = 1) (zero : g s = 0) (hx : ∀ i, g (x i) = 1) (t : ℚ) :
    test s x (fun i => h (x i) - t) :=
  ⟨h - t • g,by simp [one,zero],fun i => by simp [hx]⟩

theorem separate (one : h s = 1) (zero : g s = 0) (hx : ∀ i, g (x i) = 1)
    (ne : offset s h (x i) ≠ offset s h (x j)) :
    ∃ f, test s x f ∧ f i = 0 ∧ f j = 0 := by
  obtain ⟨m,hm⟩ : ∃ m : Dual ℚ V,
      ∀ _ : Unit, m (offset s h (x i) - offset s h (x j)) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero _ fun _ => sub_ne_zero.mpr ne
  let k := adjust s h m
  have nz : k (x i) - k (x j) ≠ 0 := by
    unfold k
    rw [adjust_apply,adjust_apply,← map_sub]
    exact hm ()
  let r := (h (x j) - h (x i)) / (k (x i) - k (x j))
  let l := h + r • k
  have eq : l (x i) = l (x j) := by
    calc
      _ = h (x i) + r * (k (x i) - k (x j)) + r * k (x j) := by
        simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := by
        rw [show r * (k (x i) - k (x j)) = _ from div_mul_cancel₀ _ nz]
        simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
        ring
  exact ⟨_,shift (h := l) (by simp [l,k,one,adjust_self one]) zero hx (l (x j)),
    sub_eq_zero.mpr eq,sub_self _⟩

theorem cap (a : Cone V) (ok : ∀ i, a.allowed (x i)) (t : Finset I)
    (flat : ∀ i ∈ t, ∀ j ∈ t, offset a.target a.height (x i) =
      offset a.target a.height (x j)) : (t.image fun i => a.height (x i)).card ≤ 3 := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  apply a.cap (offset a.target a.height (x i))
  intro r hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  rw [flat i hi j hj,offset,sub_add_cancel]
  exact ok j

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
