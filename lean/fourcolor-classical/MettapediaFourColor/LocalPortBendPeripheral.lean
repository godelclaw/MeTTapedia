import MettapediaFourColor.LocalPortBendMerge

/-!
# A boundary exchange with both centres restored

No order of the three returning paths is required. Only the
position of the moving terminal, and which of the two centres
sees it, enter the final choice.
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

theorem peripheral (h : Swap H z a b c x y) (disk : Divides H z) (wheel : Wheel H x v)
    (adj : H.Adj x y) (kx : H.Adj k x) (ky : H.Adj k y) (spare : Spare H z x y k)
    (near : k ∈ Set.range z) (top : k ≠ z 0) (bottom : k ≠ z 3)
    (old : b k = code (!a)) : Wins H z (move a b x k) := by
  obtain ⟨j,mark⟩ := on_triple h.before.2.1 near old
  have ne : j ≠ 0 := by
    intro e
    subst j
    cases a
    · exact bottom mark.symm
    exact top mark.symm
  obtain ⟨p,hp,pins⟩ := reserve h disk wheel adj kx ky old
  obtain ⟨q,hq,eq⟩ := one_colour h disk
  have hv := edge_check h kx old hp hq spare eq pins
  refine ⟨_,hv,leaf ne ?_ (same_triple h old eq p) ?_ ?_⟩
  · rw [hq.2,read h.after.2.1]
  · change merged a z b x k p q (ends z (!a) j) = _
    rw [mark]
    simp [merged,join]
  intro i other
  change bit (ink 2) (merged a z b x k p q (ends z (!a) i)) = _
  have ik : ends z (!a) i ≠ k := fun e => other
    (terminals h disk _ (e.trans mark.symm))
  have ix : ends z (!a) i ≠ x := fun e => offX h ⟨_,e⟩
  rw [hv.2]
  simp only [move,ite_eq_right ik,ite_eq_right ix,read h.before.2.1]

theorem either_peripheral (h : Swap H z a b c x y) (disk : Divides H z)
    (wheel : Wheel H x v) (adj : H.Adj x y) (kx : H.Adj k x) (ky : H.Adj k y)
    (spare : Spare H z x y k) (near : k ∈ Set.range z) (top : k ≠ z 0) (bottom : k ≠ z 3) :
    Wins H z (move a b x k) ∨ Wins H z (move (!a) c x k) := by
  rcases bits a (b k) with e | e
  · right
    apply peripheral h.rev disk wheel adj kx ky spare near top bottom
    rw [Bool.not_not,← h.same _ kx.symm ky.ne,e]
  exact .inl (peripheral h disk wheel adj kx ky spare near top bottom e)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
