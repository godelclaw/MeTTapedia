import MettapediaFourColor.LocalPortBendNative

/-!
# Terminals in an exchange

The three terminals of each kind are distinct because in one
partition they lie in different components. The same separation
permits a single colour on the entire triple.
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
variable {v : Fin 7 → W} {j' : Fin 3}

theorem even_apart (h : Swap H z a b c x y) (disk : Divides H z) :
    Apart H c (ends z a) := by
  have t := apart disk h.after
  rwa [Bool.not_not] at t

theorem terminals (h : Swap H z a b c x y) (disk : Divides H z) (u : Bool) :
    Function.Injective (ends z u) := by
  rcases (show ∀ u v : Bool, u = v ∨ u = !v by decide) u a with rfl|e
  · intro i j eq
    exact even_apart h disk _ _ (eq ▸ Reachable.rfl)
  rw [e]
  intro i j eq
  exact apart disk h.before _ _ (eq ▸ Reachable.rfl)

theorem index_split : ∀ i : Fin 6, ∃ a : Bool, ∃ j, pos a j = i := by decide

theorem boundary_inj (h : Swap H z a b c x y) (disk : Divides H z) :
    Function.Injective z := by
  intro i j
  obtain ⟨s,t,rfl⟩ := index_split i
  obtain ⟨u,w,rfl⟩ := index_split j
  intro eq
  have l := (read h.before.2.1 s t).symm.trans
    ((congrArg b eq).trans (read h.before.2.1 u w))
  have same := (show ∀ s u : Bool, code s = code u → s = u by decide) _ _ l
  subst u
  rw [terminals h disk s eq]

theorem offY (h : Swap H z a b c x y) : y ∉ Set.range z := by
  rintro ⟨i,rfl⟩
  exact distinct a (h.cy.symm.trans
    ((same_rim h.before.2.1 h.after.2.1 i).symm.trans h.by'))

theorem one_colour (h : Swap H z a b c x y) (disk : Divides H z) :
    ∃ q, Lift H c q ∧ ∀ i, q (ends z a i) = q (ends z a 0) :=
  equalize h.after.1 (even_apart h disk) (read h.after.2.1 a)

theorem reserve (h : Swap H z a b c x y) (disk : Divides H z) (wheel : Wheel H x v)
    (adj : H.Adj x y) (kx : H.Adj k x) (ky : H.Adj k y) (old : b k = code (!a)) :
    ∃ p, Lift H b p ∧ ∀ i, H.Adj x i → i ≠ k → b i = code (!a) → p k ≠ p i := by
  obtain ⟨r,sep,tags,all⟩ := triple h disk wheel le_rfl adj
  obtain ⟨p,hp,pins⟩ := equalize h.before.1 sep tags
  obtain ⟨j,rfl⟩ := all k kx.symm ((h.same k kx.symm ky.ne).symm.trans old)
  let q := Vertex.flip H p (ink 2) (r j)
  have hq : Lift H b q := toggle hp _
  refine ⟨q,hq,fun i xi ne tag => ?_⟩
  by_cases iy : i = y
  · subst i; exact hq.1 ky
  obtain ⟨l,rfl⟩ := all _ xi ((h.same _ xi iy).symm.trans tag)
  have no : ¬ (graph H b).Reachable (r j) (r l) :=
    fun path => ne (congrArg r (sep _ _ path).symm)
  simp only [q,Vertex.flip,underlying hp,ite_eq_left Reachable.rfl,
    ite_eq_right no,pins j,pins l]
  exact (show ∀ p : Ink, p + ink 2 ≠ p by decide +kernel) _


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
