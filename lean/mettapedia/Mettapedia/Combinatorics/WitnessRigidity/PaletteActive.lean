import Mettapedia.Combinatorics.WitnessRigidity.PaletteFrame

/-!
# A binary quadratic has a site with nonzero curvature
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type*} {p v : Input I} {q : Input I → F}

theorem site_constant (h : Quadratic q) {c : F}
    (b : ∀ p ∈ legal I, q p ≠ c) (a : ∀ t : F, p + t • v ∈ legal I)
    (n : sq q v = 0) : q (p+v) = q p := by
  rw [tilt_add (f := q) p v,n,add_zero]
  have e : tilt q v p = 0 := by
    by_contra f
    let t := (c-q p) / tilt q v p
    have d := b _ (a t)
    rw [tilt_line h,n,mul_zero,add_zero,show t * tilt q v p = c-q p from div_mul_cancel₀ _ f] at d
    exact d (by ring)
  rw [e,add_zero]

def OnSite (i : I) (v : Input I) := v ∈ legal I ∧
  ∀ j, j ≠ i → v.1 j = 0 ∧ v.2 j = 0

theorem site_line {i : I} (s : OnSite i v) (g : p ∈ legal I) (z : p.1 i = 0)
    (t : F) : p + t • v ∈ legal I := by
  intro j u
  by_cases a : j = i
  · subst j
    simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul,z,
      zero_add,mul_eq_zero] at u
    rcases u with u|u
    · simp [u,show p.2 i = 0 from g i z]
    simp [show v.2 i = 0 from s.1 i u,show p.2 i = 0 from g i z]
  simp [(s.2 j a).2,g j (by simpa [(s.2 j a).1] using u)]

theorem active_site [Fintype I] (h : Quadratic q) {c : F}
    (b : ∀ p ∈ legal I, q p ≠ c) (live : ∃ p ∈ legal I, q p ≠ q 0) :
    ∃ (i : I) (v : Input I), OnSite i v ∧ sq q v ≠ 0 := by
  classical
  by_contra! e
  have f : ∀ A : Finset I, ∀ p ∈ legal I, (∀ j ∉ A, p.1 j = 0) → q p = q 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro p g z
      have u : p = 0 := Prod.ext (funext fun j => z j (by simp))
        (funext fun j => g j (z j (by simp)))
      rw [u]
    | @insert i T n ih =>
      intro p g z
      let v : Input I := (Pi.single i (p.1 i),Pi.single i (p.2 i))
      have d : OnSite i v := by
        refine ⟨?_,fun j jn => by simp [v,jn]⟩
        intro j u
        by_cases ji : j = i
        · subst j; simpa [v] using g i (by simpa [v] using u)
        simp [v,ji]
      have r : (p-v).1 i = 0 := by simp [v]
      have l : p-v ∈ legal I := by
        intro j u
        by_cases ji : j = i
        · simp [ji,v]
        simpa [v,ji] using g j (by simpa [v,ji] using u)
      have k := site_constant h b (site_line d l r) (e i v d)
      rw [sub_add_cancel] at k
      rw [k]
      apply ih _ l
      intro j t
      by_cases ji : j = i
      · exact ji.symm ▸ r
      simp [v,ji,z j (by simp [t,ji])]
  obtain ⟨p,g,n⟩ := live
  exact n (f univ p g (by simp))

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
