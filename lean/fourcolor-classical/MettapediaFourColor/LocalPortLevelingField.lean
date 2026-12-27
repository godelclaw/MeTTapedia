import MettapediaFourColor.LocalPortLevelingReading

/-!
# Executing a balanced set of exchanges on the entire cap
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
  {C : Frame G I} {f : Sym2 V → Ink} {a b : Colour} {w : Rails.Word I}
  {t : Rails.Port I → F2} {l : List (Rails.Port I)}

omit [DecidableEq V] in
theorem inside (x y : V) (u : C.side x) (v : C.side y)
    (p : Rails.Port I → Sym2 V → Ink)
    (h : ∀ i, Thread G (band C f a b) (C.src i) (names C f a b i)
      (change a b w t i) (p i)) (U : Finset (Rails.Port I)) (live : f s(x, y) ≠ 0) :
    (f + ∑ i ∈ U, (pulse (C.dst i) (C.src i) (change a b w t i) + p i)) s(x, y) ≠ 0 := by
  have off (i) : pulse (C.dst i) (C.src i) (change a b w t i) s(x, y) = 0 := by
    apply ite_eq_right
    intro eq
    rcases Sym2.eq_iff.mp eq with d|d
    · exact C.far i (d.1 ▸ u)
    exact C.far i (d.2 ▸ v)
  simp only [Pi.add_apply,Finset.sum_apply,off,zero_add]
  by_cases e : (band C f a b).Adj x y
  · have pick (i) : p i s(x, y) = 0 ∨ p i s(x, y) = shade a + shade b := by
      rcases (h i).support x y with q|⟨q,_⟩
      · exact .inl q
      rw [q]
      unfold change liftBit
      simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      split <;> simp
    rcases supported U _ _ pick with d|d
    · simpa only [d,add_zero]
    rw [d]
    rcases e.2.2.2 with z|z
    · rw [z,(swap_ink _ _).1]; exact shade_ne _
    rw [z,(swap_ink _ _).2]; exact shade_ne _
  have none (i) (_ : i ∈ U) : p i s(x, y) = 0 :=
    ((h i).support x y).resolve_right (fun k => e k.2.1)
  rwa [Finset.sum_eq_zero none,add_zero]

variable [Fintype V] [DecidableRel G.Adj]

theorem realize (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (p : l.Nodup) (all : ∀ i, i ∈ l ↔ InPair a b w i)
    (eq : ∀ z, tally l (names C f a b) t z = tally l (names C f a b) (before a b w) z) :
    Supplies C (after a b w t) := by
  classical
  let c := change a b w t
  let rootAt := names C f a b
  choose q u using fun i => thread_of_reachable g (H := band C f a b)
    (fun _ _ d => d.1) (c i) (reach (band C f a b) (C.src i))
  let path i := pulse (C.dst i) (C.src i) (c i) + q i
  have z (i) : Boundary G (path i) (pin (C.dst i) (c i) + pin (rootAt i) (c i)) :=
    (pulse_boundary g (C.edge i).symm _).next (u i).ends
  have edge (i j) : path i s(C.src j,C.dst j) = if j = i then change a b w t i else 0 := by
    have d := ((u i).support (C.src j) (C.dst j)).resolve_right
      (fun z => C.far j z.2.1.2.2.1)
    simp only [path,Pi.add_apply,d,add_zero,pulse,
      show s(C.dst i, C.src i) = s(C.src i, C.dst i) from Sym2.eq_swap,C.inj,c]
  have showW := read_change (U := l.toFinset)
    (fun i => (List.mem_toFinset).trans (all i)) r path edge
  refine ⟨_,⟨?_,?_⟩,showW⟩
  · intro x hx y xy
    by_cases v : C.side y
    · exact inside x y hx v q u _ (h.live _ hx _ xy)
    obtain ⟨i,rfl,rfl⟩ := C.cover _ _ hx v xy
    exact (showW i).trans_ne (shade_ne _)
  intro x hx y j k xy xj xk yj yk jk
  have s := boundary_sum l.toFinset z _ _ _ _ xy xj xk yj yk jk
  have off (i) : x ≠ C.dst i := fun d => C.far i (d ▸ hx)
  simp only [Finset.sum_apply,Pi.add_apply,pin,ite_eq_right (off _),zero_add] at s
  have zero := cancel p eq x (shade a + shade b)
  simp only [pin] at zero
  have s0 := s.trans zero
  simp only [Pi.add_apply,Finset.sum_apply]
  refine Eq.trans ?_
    ((congrArg₂ (· + ·) (h.sum _ hx _ _ _ xy xj xk yj yk jk) s0).trans (zero_add _))
  ac_rfl

end Leveling

end
end FourColor.Augment.Local.Port.Height
