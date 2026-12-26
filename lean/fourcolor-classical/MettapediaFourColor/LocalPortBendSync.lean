import MettapediaFourColor.LocalPortBendRoutes

/-!
# Synchronising the exterior colours

In the first partition the three components at y,u,o can be
flipped independently. In the second partition the components at
s,t are independent. These are whole exterior colourings.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

theorem toggle (hp : Lift H b p) (i : W) :
    Lift H b (Vertex.flip H p (ink 2) i) := by
  refine ⟨Vertex.flip_proper hp.1,fun j => ?_⟩
  unfold Vertex.flip
  split <;> simp only [same_bit,hp.2]

theorem align (hp : Lift H b p) (tag : b i = b j)
    (diff : ¬ (graph H b).Reachable i j) :
    ∃ q, Lift H b q ∧ q i = q j ∧
      ∀ v, ¬ (graph H b).Reachable i v → q v = p v := by
  by_cases eq : p i = p j
  · exact ⟨p,hp,eq,fun _ _ => rfl⟩
  refine ⟨_,toggle hp i,?_,?_⟩
  · have act := (show ∀ x y : Ink, bit (ink 2) x = bit (ink 2) y →
        x ≠ y → x + ink 2 = y by decide +kernel) _ _
        ((hp.2 i).trans (tag.trans (hp.2 j).symm)) eq
    simp only [Vertex.flip,underlying hp,ite_eq_left Reachable.rfl,ite_eq_right diff,act]
  intro v sep
  simp only [Vertex.flip,underlying hp,ite_eq_right sep]

variable (g : Corner H z x y k s u m o w t l)
  (h : Swap H z a b c x y) (f : Colours a b c k s u m o w t)

include g h f in
theorem sync (disk : Divides H z) :
    ∃ p q, Lift H b p ∧ Lift H c q ∧ p u = p y ∧ p o = p y ∧ q s = q t := by
  obtain ⟨p,hp⟩ := h.before.1
  obtain ⟨q,hq⟩ := h.after.1
  have sep := (outgoing g h f disk).separate
  have ky : (graph H b).Adj k y := ⟨g.ky,f.k1.trans h.by'.symm⟩
  have uy : ¬ (graph H b).Reachable u y := fun e =>
    (show (1 : Fin 3) ≠ 0 by decide) (sep 1 0 (e.trans ky.symm.reachable))
  have oy : ¬ (graph H b).Reachable o y := fun e =>
    (show (2 : Fin 3) ≠ 0 by decide) (sep 2 0 (e.trans ky.symm.reachable))
  have ou : ¬ (graph H b).Reachable o u := fun e =>
    (show (2 : Fin 3) ≠ 1 by decide) (sep 2 1 e)
  obtain ⟨p₁,h₁,e₁,_⟩ := align hp (f.u1.trans h.by'.symm) uy
  obtain ⟨p₂,h₂,e₂,keep⟩ := align h₁ (f.o1.trans h.by'.symm) oy
  obtain ⟨q₁,h₃,e₃,_⟩ := align hq (f.s2.trans f.t2.symm) (gap g h f disk)
  exact ⟨p₂,q₁,h₂,h₃,(keep u ou).trans (e₁.trans (keep y oy).symm),e₂,e₃⟩

theorem phase (hb : Lift H b p) (hc : Lift H c q) (path : (Common H b c).Reachable i j) :
    p i + q i = p j + q j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | @tail x y _ e ih =>
    have step {b : W → F2} {p : W → Ink} (hp : Lift H b p)
        (e : (graph H b).Adj x y) : p x + p y = ink 2 := by
      rw [← underlying hp] at e
      exact e.2
    exact ih.trans ((show ∀ a b c d : Ink, a + b = c + d → a + c = b + d
      by decide +kernel) _ _ _ _ ((step hb e.1).trans (step hc e.2).symm))


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
