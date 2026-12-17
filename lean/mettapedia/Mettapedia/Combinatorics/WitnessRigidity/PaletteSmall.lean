import Mettapedia.Combinatorics.WitnessRigidity.PaletteDoubling

/-!
# Single outputs on two parallel slices
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type} {Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
    {q : Input I → F}

def Small (P : Input I → Y) (q : Input I → F) :=
  ∀ c : F, c ≠ 0 → ∀ a ∈ legal I, ∀ b ∈ legal I, q a = c → q b = c → P a = P b

omit [Module F Y] [AddCommGroup Y] in
theorem Small.representative (a : Small P q) (c : F) (e : c ≠ 0) :
    ∃ y : Y, ∀ p ∈ legal I, q p = c → P p = y := by
  by_cases k : ∃ p ∈ legal I, q p = c
  · obtain ⟨p,h,n⟩ := k
    exact ⟨P p,fun r g l => a c e r g p h l n⟩
  exact ⟨P 0,fun r g l => False.elim (k ⟨r,g,l⟩)⟩

theorem Small.realize (a : Small P q) (h : Quadratic P) (s : Separating P)
    (test : Quadratic q) : ∃ R : (Y →ₗ[F] F) → Input I → F, Cut q R := by
  obtain ⟨u,eu⟩ := a.representative 1 one_ne_zero
  obtain ⟨v,ev⟩ := a.representative (-1) (by decide)
  let R (L : Y →ₗ[F] F) (p : Input I) := L (P p) + (L u + L v) - q p * (L v - L u)
  refine ⟨R,test,?_,?_,?_⟩
  · intro l
    have d := quad_post h l 0
    intro x y z
    have t := test x y z
    have g := d x y z
    simp only [R,polar,sub_zero] at t g ⊢
    linear_combination g - (l v - l u) * t
  · intro p g n L
    rcases (show ∀ c : F, c ≠ 0 → c = 1 ∨ c = -1 by decide) _ n with b|b
    · unfold R
      rw [eu p g b,b]
      linear_combination triple (L u)
    · unfold R
      rw [ev p g b,b]
      linear_combination triple (L v)
  intro x y f r
  apply s
  by_contra n
  obtain ⟨L,l⟩ := Projective.exists_dual_ne_zero F (sub_ne_zero.mpr n)
  apply l
  have g := r L
  simp only [R,f] at g
  rw [map_sub]
  linear_combination g

theorem Small.pair [Fintype I] (m : 3 ≤ Fintype.card I) (a : Small P q)
    (h : Quadratic P) (s : Separating P) (test : Quadratic q) :
    ∃ c, ∀ p : Input I, q p ≠ c := by
  obtain ⟨R,r⟩ := a.realize h s test
  obtain ⟨d,k⟩ := r.sparse m
  obtain ⟨c,n,f⟩ := (show ∀ d : F, ∃ c : F, 0 ≠ c ∧ d ≠ c by decide) d
  exact ⟨c,fun p => (k p).elim (fun e => e.symm ▸ n) (fun e => e.symm ▸ f)⟩

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
