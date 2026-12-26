import MettapediaFourColor.LocalPortBendTripleSync

/-!
# Removing all remote reverse changes at once

Use the second colouring on the first layer, which only loses
vertices relative to that colouring. On the second layer the
only new vertex relative to the first colouring is x. Its three
retained neighbours can all be assigned the same colour.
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

theorem high (hp : Lift H b p) (e : H.Adj i j) (eq : b i = b j) :
    (p i).1 ≠ (p j).1 := by
  intro t
  apply hp.1 e
  apply Prod.ext t
  rw [← bit_eq,← bit_eq,hp.2,hp.2,eq]

theorem localize {n : ℕ} [NeZero n] {v : Fin n → W} (h : Swap H z a b c x y)
    (disk : Divides H z) (wheel : Wheel H x v) (size : n ≤ 7) (adj : H.Adj x y) :
    Viable H (move a b x y) := by
  obtain ⟨r,sep,tags,all⟩ := triple h disk wheel size adj
  obtain ⟨p,hp,pins⟩ := equalize h.before.1 sep tags
  obtain ⟨q,hq⟩ := h.after.1
  let d := move a b x y
  have dx : d x = code (!a) := by simp [d,move,adj.ne]
  have dy : d y = code a := by simp [d,move]
  have unchanged {i} (ix : i ≠ x) (iy : i ≠ y) : d i = b i := by simp [d,move,ix,iy]
  have first {i} (e : d i = code a) : c i = code a := by
    by_cases iy : i = y
    · exact iy ▸ h.cy
    have ix : i ≠ x := fun f => distinct a (e.symm.trans ((congrArg d f).trans dx))
    exact h.stay i ix ((unchanged ix iy).symm.trans e)
  have last {i} (ix : i ≠ x) (e : d i ≠ code a) : b i = code (!a) := by
    have iy : i ≠ y := fun f => e ((congrArg d f).trans dy)
    exact (bits a _).resolve_left (fun f => e ((unchanged ix iy).trans f))
  let second (i) := if i = x then (p (r 0)).1 + 1 else (p i).1
  have clash {i} (e : H.Adj x i) (ne : d i ≠ code a) : second x ≠ second i := by
    have iy : i ≠ y := fun f => ne ((congrArg d f).trans dy)
    obtain ⟨j,rfl⟩ := all i e ((h.same i e iy).symm.trans (last e.ne.symm ne))
    simp only [second,ite_true,ite_eq_right e.ne.symm,pins j]
    exact (show ∀ u : F2, u + 1 ≠ u by decide) _
  apply viable_iff.mpr
  refine ⟨fun i => if d i = code a then (q i).1 else second i,fun i j e => ?_⟩
  have eq : d i = d j := e.2
  dsimp only
  rw [eq]
  split
  · next t => exact high hq e.1 ((first (eq.trans t)).trans (first t).symm)
  next t =>
    have u : d i ≠ code a := fun l => t (eq.symm.trans l)
    by_cases ix : i = x
    · subst i; exact clash e.1 t
    by_cases jx : j = x
    · subst j; exact (clash e.1.symm u).symm
    simp only [second,ite_eq_right ix,ite_eq_right jx]
    exact high hp e.1 ((last ix u).trans (last jx t).symm)

theorem no_tail {n : ℕ} [NeZero n] {v : Fin n → W} (h : Swap H z false b c x y)
    (disk : Divides H z) (wheel : Wheel H x v) (size : n ≤ 7) (adj : H.Adj x y)
    (tight : Tight H z b c) : ∀ i, i ≠ x → i ≠ y → b i = c i := by
  have mid : Between b c (move false b x y) := by
    intro i
    unfold move
    split
    · next e => exact .inr (e ▸ h.cy.symm)
    split
    · next e => exact .inr (e ▸ h.cx.symm)
    exact .inl rfl
  have diff : move false b x y ≠ b := by
    intro eq
    have atX := congrFun eq x
    exact distinct false (by simpa [move,adj.ne,h.bx] using atX.symm)
  have done := (tight.jump _ mid (localize h disk wheel size adj)).resolve_left diff
  intro i ix iy
  simpa [move,ix,iy] using congrFun done i


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
