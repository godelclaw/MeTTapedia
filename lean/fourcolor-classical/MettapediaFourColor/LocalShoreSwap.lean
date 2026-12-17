import MettapediaFourColor.LocalShorePair

/-!
# Exchange along an actual two-colour component

Route the difference of the two colours between the exterior ends of
the chosen ports, using the two port edges and an internal walk. The
difference vanishes on edges traversed twice, so there is no need to
choose a simple walk. The resulting word still has a full witness.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f : Sym2 V → Ink}
  {C : Frame G I} {w : Word I} {a b : Dye} {i j : Port I}

def trade (w : Word I) (a b : Dye) (i j : Port I) : Word I :=
  fun k => if k = i ∨ k = j then (if k.1 then b else a) else w k

theorem swap_ink (x y : Ink) : x + (x + y) = y ∧ y + (x + y) = x :=
  (by decide +kernel : ∀ u v : Ink, u + (u + v) = v ∧ v + (u + v) = u) x y

theorem traded {k : Port I} (h : Plus a b w k) :
    shade (w k) + (shade a + shade b) = shade (if k.1 then b else a) := by
  rw [h]
  split
  · exact (swap_ink _ _).1
  exact (swap_ink _ _).2

variable [Fintype V] [DecidableRel G.Adj]

theorem switch (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (li : Plus a b w i) (lj : Plus a b w j) (ne : i ≠ j)
    (p : (band C f a b).Reachable (C.src i) (C.src j)) :
    Supplies C (trade w a b i j) := by
  let c := shade a + shade b
  let label := fun t => s(C.src t,C.dst t)
  let hit := fun t => pulse (C.src t) (C.dst t) c
  obtain ⟨l,u⟩ := thread_of_reachable g (H := band C f a b) (fun _ _ e => e.1) c p
  let k := (hit i + l) + hit j
  have b1 : Boundary G (hit i) (pin (C.dst i) c + pin (C.src i) c) := by
    rw [add_comm]
    exact pulse_boundary g (C.edge i) c
  have b2 : Boundary G k (pin (C.dst i) c + pin (C.dst j) c) :=
    (b1.next u.ends).next (pulse_boundary g (C.edge j) c)
  have change (t : Port I) : (f+k) (label t) = shade (trade w a b i j t) := by
    have d : l (label t) = 0 := (u.support (C.src t) (C.dst t)).resolve_right
      (fun z => C.far t z.2.1.2.2.1)
    have side (m : Port I) : hit m (label t) = if t = m then c else 0 := by
      simp only [hit,pulse,label,C.inj]
    have z : f (label t) = shade (w t) := r t
    simp only [k,Pi.add_apply,side,d,z,add_zero,trade]
    by_cases v : t = i
    · subst t
      simpa [ne,c] using traded li
    by_cases m : t = j
    · subst t
      simpa [v,c] using traded lj
    simp [v,m]
  refine ⟨f+k,⟨?_,?_⟩,change⟩
  · intro x hx y e
    by_cases hy : C.side y
    · have off (t) : hit t s(x,y) = 0 := by
        apply ite_eq_right
        intro z
        rcases Sym2.eq_iff.mp z with d|d
        · exact C.far _ (d.2 ▸ hy)
        exact C.far _ (d.1 ▸ hx)
      simp only [k,Pi.add_apply,off,add_zero,zero_add]
      rcases u.support x y with d|⟨d,v,_⟩
      · rw [d,add_zero]
        exact h.live _ hx _ e
      rw [d]
      rcases v.2.2.2 with z|z
      · rw [z,(swap_ink _ _).1]
        exact shade_ne _
      rw [z,(swap_ink _ _).2]
      exact shade_ne _
    obtain ⟨t,rfl,rfl⟩ := C.cover _ _ hx hy e
    exact (change t).trans_ne (shade_ne _)
  intro x hx y z d xy xz xd yz yd zd
  have v := h.sum _ hx _ _ _ xy xz xd yz yd zd
  have q := b2 _ _ _ _ xy xz xd yz yd zd
  have off (t) : x ≠ C.dst t := fun e => C.far t (e ▸ hx)
  simp only [Pi.add_apply,pin,ite_eq_right (off _),zero_add] at q
  simp only [Pi.add_apply]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) v q).trans (zero_add _))
  ac_rfl

end
end FourColor.Augment.Local.Rails
