import MettapediaFourColor.ShoreTable

/-!
# Three remaining names and four prohibitions

One name has two prohibitions. If the single prohibitions coincide,
give that common value to the first name. Otherwise give it any
available value. One transposition then suffices for the other two.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

abbrev Rim := Fin 6 → Ink

variable {x y : Rim} {a b c d e f g h t m n u v : Ink}

theorem fresh (a b c : Ink) : ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  revert a b c
  decide +kernel

theorem fourth {t : Ink} (h : t ≠ a) (i : t ≠ b) (j : t ≠ c)
    (k : a ≠ b) (l : a ≠ c) (m : b ≠ c) (z : Ink) :
    z = a ∨ z = b ∨ z = c ∨ z = t := by
  by_contra! p
  have bound := Finset.card_le_univ ({z,t,a,b,c} : Finset Ink)
  simp [← Finset.card_univ,Shores.order,h,i,j,k,l,m,p] at bound

theorem pair (h : a ≠ b) (i : t ≠ u) :
    ∃ σ : Equiv.Perm Ink, σ a = t ∧ σ b = u := by
  let f := Equiv.swap a t
  have z : f a = t := Equiv.swap_apply_left a t
  refine ⟨f.trans (Equiv.swap (f b) u),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply]
  exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne h) (by rwa [z])).trans z

theorem triple (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v) :
    ∃ σ : Equiv.Perm Ink, σ a = t ∧ σ b = u ∧ σ c = v := by
  obtain ⟨f,l,r⟩ := pair ab tu
  refine ⟨f.trans (Equiv.swap (f c) v),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply]
    exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne ac) (by rwa [l])).trans l
  rw [Equiv.trans_apply]
  exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne bc) (by rwa [r])).trans r

theorem distribute (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (forced : m = n → m ≠ t ∧ m ≠ u ∧ m ≠ v) :
    ∃ σ : Equiv.Perm Ink, σ a = t ∧ σ b ≠ u ∧ σ b ≠ v ∧ σ c ≠ m ∧ σ d ≠ n := by
  obtain ⟨z,l,r,k,p⟩ : ∃ z, z ≠ t ∧ z ≠ u ∧ z ≠ v ∧ (m = n → z = m) := by
    by_cases eq : m = n
    · obtain ⟨l,r,k⟩ := forced eq
      exact ⟨m,l,r,k,fun _ => rfl⟩
    obtain ⟨z,l,r,k⟩ := fresh t u v
    exact ⟨z,l,r,k,fun e => (eq e).elim⟩
  obtain ⟨f,g,h⟩ := pair ab l.symm
  have clean : f c = m ∨ f d = n → m ≠ n := by
    rintro (e|e) same
    · exact f.injective.ne bc (h.trans ((p same).trans e.symm))
    exact f.injective.ne bd (h.trans ((p same).trans (same.trans e.symm)))
  by_cases ok : f c ≠ m ∧ f d ≠ n
  · exact ⟨f,g,h.symm ▸ r,h.symm ▸ k,ok⟩
  push Not at ok
  have step : f c = m ∨ f d = n := or_iff_not_imp_left.mpr ok
  refine ⟨(Equiv.swap c d).trans f,?_,?_,?_,?_,?_⟩
  · rwa [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ac ad]
  · rwa [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne bc bd,h]
  · rwa [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne bc bd,h]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]
    have ne := clean step
    rcases step with e|e
    · rw [← e]
      exact f.injective.ne cd.symm
    rwa [e,ne_comm]
  rw [Equiv.trans_apply,Equiv.swap_apply_right]
  have ne := clean step
  rcases step with e|e
  · rwa [e]
  rw [← e]
  exact f.injective.ne cd

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
