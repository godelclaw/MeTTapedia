import MettapediaFourColor.LocalPortMomentClass
import MettapediaFourColor.LocalPortMomentFrame
import MettapediaFourColor.LocalPortMomentFlanks

/-!
# Strict growth at a five, five, six triangle

Sum the identity over the entire exterior. Each defect on the full
graph occurs with the same multiplicity, one factor of four for each
removed vertex. In particular at least one of the flank openings
has greater mass than the opening between the two fives.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p : W → Ink} {u v : W}
namespace Triangle

variable {x y h : W} {z : Fin 7 → W} {d : Gap}

namespace Frame
variable [Fintype W] [DecidableEq W]

theorem writes (x y h : W) (f : (W → Ink) → ℤ) :
    ∑ p : W → Ink, ∑ a, ∑ b, ∑ c, f (write p x y h a b c) = 64 * ∑ p, f p := by
  let k := fun p => ∑ c, f (Function.update p h c)
  let l := fun p => ∑ b, k (Function.update p y b)
  rw [show (64:ℤ) = 4 * (4 * 4) by decide, mul_assoc (4:ℤ),mul_assoc (4:ℤ),
    ← fourfold h f,← fourfold y k,← fourfold x l]
  rfl

omit [Fintype W] in
theorem restore (x y h : W) (p : W → Ink) (a b c : Ink) :
    Vertex.Route (erase G (inside x y h)) p (write p x y h a b c) :=
  (isolated (show inside x y h x from .inl rfl) p a).trans
    ((isolated (show inside x y h y from .inr (.inl rfl)) _ b).trans
      (isolated (show inside x y h h from .inr (.inr rfl)) _ c))

variable {P : (W → Ink) → Prop} (f : Frame G x y h z)
include f

theorem measure (st : Stable (erase G (inside x y h)) P)
    (eq : ∀ p, realizes G x y h z d p ↔ Defect G u v p) :
    ways (slice (erase G (inside x y h)) P) z d = 64 * count P G u v := by
  unfold count
  rw [← writes x y h (fun p => if Defect G u v p ∧ P p then (1:ℤ) else 0)]
  unfold ways slice
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases ok : Vertex.Proper (erase G (inside x y h)) p
  · have eqP (a b c) := st ok (restore x y h p a b c)
    by_cases hp : P p
    · rw [ite_eq_left ⟨ok,hp⟩,tally_eq]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [← eq,f.update,ok,true_and,eqP,hp,and_true]
    simp [eqP,hp]
  simp only [← eq,f.update,ok,false_and,ite_false,Finset.sum_const_zero]

theorem class_identity (disk : Divides (erase G (inside x y h)) z)
    (st : Stable (erase G (inside x y h)) P) (no : ∀ p, P p → ¬ Vertex.Proper G p) :
    count P G h (z 0) + count P G h (z 4) = 3 * count P G x y := by
  have cl := st.closed
  have r := flanks disk cl
    (fun p hp i => cl.good p hp ⟨f.far i,f.far (i+1),f.rim i⟩)
    (fun p hp a b c fi =>
      no _ ((st (cl.good p hp) (restore x y h p a b c)).mpr (Finset.mem_filter.mp hp).2.2)
        (complete ((f.update _ a b c .closed).mpr ⟨cl.good p hp,fi⟩)))
  rw [f.measure st (fun _ => f.left),f.measure st (fun _ => f.right),
    f.measure st (fun _ => f.pair)] at r
  omega

theorem identity (disk : Divides (erase G (inside x y h)) z)
    (no : ∀ p, ¬ Vertex.Proper G p) :
    mass G h (z 0) + mass G h (z 4) = 3 * mass G x y := by
  simpa only [count_all] using f.class_identity disk (.all _) (fun p _ => no p)

theorem growth (disk : Divides (erase G (inside x y h)) z)
    (no : ∀ p, ¬ Vertex.Proper G p) (e : Defect G x y p) :
    mass G x y < mass G h (z 0) ∨ mass G x y < mass G h (z 4) := by
  have m := positive e
  have t := f.identity disk no
  omega

end Frame
end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
