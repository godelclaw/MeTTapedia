import Mettapedia.Combinatorics.WitnessRigidity.InteriorVolume

/-!
# A ternary multiplier below nine quarters

A multiplier preserving order on a table with at least four extra
affine parameters must omit one of its three possible values.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem omits (nn : 0 < n) (o : Vanishes f n) (lg : LinearForm g) (deep : Vanishes (f*g) n)
    (dim : 1+n+4 ≤ finrank F (readings f)) (total : 4*weight f < 9*2^n) :
    ∃ a : F, ∀ x, f x ≠ 0 → g x ≠ a := by
  by_contra! all
  let z (a : F) := fun x => g x - a
  have ze (a x) : z a x = 0 ↔ g x = a := sub_eq_zero
  have lin (a) : LinearForm (z a) := lg.sub (LinearForm.const a)
  have good (a) : Vanishes (f*z a) n := by
    convert deep.sub (o.scale a) using 1
    ext x; simp [z,mul_sub,mul_comm]
  have pos (a) : 0 < weight (f*z a) := by
    obtain ⟨x,hx,e⟩ := all (a+1)
    exact weight_pos.mpr ⟨x,mul_ne_zero hx (mt (ze _ _).mp (by simp [e]))⟩
  have cap (a) : finrank F (readings (f*z a)) ≤ 1+n+2 := by
    apply near_cap (good _) (pos _)
    obtain ⟨x,hx,h⟩ := all a
    let d := z (a+1)*z (a-1)
    have m : Vanishes (f*d) (n-1) := by
      rw [show f*d = f*z (a+1)*z (a-1) from (mul_assoc ..).symm]
      exact (good _).mul_linear (lin _)
    have pd : 0 < weight (f*d) :=
      weight_pos.mpr ⟨x,mul_ne_zero hx (mul_ne_zero
        (mt (ze _ _).mp (by simp [h])) (mt (ze _ _).mp (by rw [h]; exact (show ∀ t : F, t ≠ t-1 by decide) a)))⟩
    have e : weight (f*z a) + weight (f*d) = weight f := by
      have c (x) : z a x ≠ 0 ∨ d x ≠ 0 := by
        by_cases t : g x = a
        · right; simp [d,z,t]
        exact .inl (mt (ze _ _).mp t)
      have j : z a * d = 0 := by
        funext x
        exact (show ∀ u v : F, (u-v)*((u-(v+1))*(u-(v-1))) = 0 by decide) _ _
      rw [overlap_weight _ c,j,mul_zero]
      simp [weight]
    have := m.minimum pd
    have := pow_pred n
    omega
  obtain ⟨a,small⟩ : ∃ a : F, 2*weight (f*z a) < 3*2^n := by
    by_contra! h
    have := three_counts f z ze
    have := h 0
    have := h 1
    have := h 2
    omega
  obtain ⟨_,v,w⟩ := dimension_cap (good a) (pos a) small.le
  have meet (b : F) (ne : a ≠ b) :
      1+n < finrank F (readings (f*z a)) ∧
      2*(weight (f*z a)+weight (f*z b)) ≤ 2*weight f + 2^n := by
    refine overlap_bound nn (good a) (lin b) ?_ ?_ dim (cap b) (v small)
    · intro x
      by_cases h : g x = a
      · exact .inr (mt (ze _ _).mp (h ▸ ne))
      exact .inl (mt (ze _ _).mp h)
    obtain ⟨x,hx,h⟩ := all (-a-b)
    have t := (show ∀ u v : F, u ≠ v → -u-v ≠ u ∧ -u-v ≠ v by decide) a b ne
    exact weight_pos.mpr ⟨x,mul_ne_zero hx (mul_ne_zero
      (mt (ze _ _).mp (h.symm ▸ t.1)) (mt (ze _ _).mp (h.symm ▸ t.2)))⟩
  have p := meet (a+1) (by simp)
  have q := meet (a-1) ((show ∀ t : F, t ≠ t-1 by decide) a)
  have e : weight (f*z a) + weight (f*z (a+1)) + weight (f*z (a-1)) = 2*weight f := by
    have u := three_counts f z ze
    rcases (show ∀ t : F, t = 0 ∨ t = 1 ∨ t = 2 by decide) a with rfl|rfl|rfl <;>
      simp only [zero_add,sub_self,show (0:F)-1 = 2 by decide,show (1:F)+1 = 2 by decide,
        show (2:F)+1 = 0 by decide,show (2:F)-1 = 1 by decide] <;> omega
  exact p.1.not_ge (w (by omega))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
