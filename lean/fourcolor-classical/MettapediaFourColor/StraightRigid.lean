import MettapediaFourColor.StraightDecision

/-!
# Connectivity of all six pairs makes exchanges mere palette permutations
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

def Solid (H : SimpleGraph V) (p : V → Ink) :=
  ∀ c d : Ink, c ≠ d → ∀ i j, (p i = c ∨ p i = d) → (p j = c ∨ p j = d) →
    (Vertex.chains H p (c+d)).Reachable i j

theorem transport (solid : Solid H p) (e : Equiv.Perm Ink) : Solid H (e ∘ p) := by
  intro c d h i j a b
  simp only [Function.comp_apply,← Equiv.eq_symm_apply] at a b
  have path := solid _ _ (e.symm.injective.ne h) i j a b
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact .refl _
  | @tail x y t u ih =>
    have prev := Vertex.two_colours
      ((reachable_iff_reflTransGen (G := Vertex.chains H p (e.symm c + e.symm d)) i x).mpr t)
    have cover : p x = e.symm c ∨ p x = e.symm d :=
      (show ∀ x y c d : Ink, (y = c ∨ y = d) → (x = y ∨ x = y+(c+d)) →
          x = c ∨ x = d by decide +kernel) _ _ _ _ a prev
    refine (ih cover).trans ((show (Vertex.chains H (e ∘ p) (c+d)).Adj x y from ⟨u.1,?_⟩).reachable)
    have opp := (show ∀ x y c d : Ink, (x = c ∨ x = d) → x+y = c+d →
      (x=c ∧ y=d) ∨ (x=d ∧ y=c) by decide +kernel) _ _ _ _ cover u.2
    rcases opp with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,add_comm]

theorem swap (solid : Solid H p) (nz : d ≠ 0) (t : V) :
    Vertex.flip H p d t = Equiv.swap (p t) (p t + d) ∘ p := by
  have ne : p t ≠ p t + d := fun h => nz (add_left_cancel (h.symm.trans (add_zero _).symm))
  have hit {j : V} (a : p j = p t ∨ p j = p t + d) :
      (Vertex.chains H p d).Reachable t j := by
    have h := solid _ _ ne t j (.inl rfl) a
    rwa [← add_assoc,ink_twice,zero_add] at h
  funext j
  simp only [Vertex.flip,Function.comp_apply]
  by_cases a : p j = p t
  · have l := hit (.inl a)
    simp [l,a]
  by_cases b : p j = p t + d
  · have l := hit (.inr b)
    simp [l,b,add_assoc]
  have miss : ¬(Vertex.chains H p d).Reachable t j :=
    fun k => (Vertex.two_colours k).elim a b
  simp [miss,Equiv.swap_apply_of_ne_of_ne a b]

theorem route (solid : Solid H p) (path : Vertex.Route H p q) :
    ∃ e : Equiv.Perm Ink, q = e ∘ p := by
  induction path with
  | refl => exact ⟨Equiv.refl _,rfl⟩
  | tail _ step ih =>
    obtain ⟨e,rfl⟩ := ih
    obtain ⟨d,nz,t,rfl⟩ := step
    exact ⟨e.trans (Equiv.swap _ _),swap (transport solid e) nz t⟩

theorem blocked {W : Type} {E : SimpleGraph W} (s : Window E) (label : W → V)
    (solid : Solid H p) (bad : ¬s.Fill (p ∘ label)) (path : Vertex.Route H p q) :
    ¬s.Fill (q ∘ label) := by
  obtain ⟨e,rfl⟩ := route solid path
  rintro ⟨a,y,h⟩
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective y
  apply bad
  refine ⟨a,y,?_⟩
  simpa only [Window.Fit,Function.comp_apply,ne_eq,Equiv.apply_eq_iff_eq] using h

end Rigid

end
end FourColor.Augment.Local.Straight
