import MettapediaFourColor.LocalPortTen

/-!
# Translating a change of names to a component exchange

The sum of two different colours is the sum of the other two.
Read the difference from the singleton sites. The intervening
sites are a single site or an adjacent pair in the complementary
two colours.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace Ten

def diff (e : Palette) (t : Phase) := paint e t (left t) + paint e t (right t)

structure Pulse (w v : Word 5) (i j l : Ten.Site) (a : Ink) : Prop where
  ij : i < j
  jl : j < l
  first : ∀ u, w u = w i → u = i
  last : ∀ u, w u = w l → u = l
  ink : w i + w l = a
  run : ∀ u, i < u → u < l →
    (u = j ∨ (u = j+1 ∧ w j + w u = a)) ∧ v u = w u + a
  keep : ∀ u, ¬ (i < u ∧ u < l) → v u = w u

private theorem sum_four : ∀ x y b c : Ink,
    x ≠ y → x ≠ b → x ≠ c → y ≠ b → y ≠ c → b ≠ c → b + c = x + y := by
  decide +kernel

theorem pulse (e : Palette) (t : Phase) :
    Pulse (paint e t) (paint e (t+1)) (left t) (root t) (right t) (diff e t) := by
  obtain ⟨ij,jl,f,g,m⟩ := rule t
  let w := paint e t
  let v := paint e (t+1)
  have first (u) (h : w u = w (left t)) := f u (e.injective h)
  have last (u) (h : w u = w (right t)) := g u (e.injective h)
  have ne : w (left t) ≠ w (right t) := fun h =>
    (ij.trans jl).ne (last _ h)
  refine ⟨ij,jl,first,last,rfl,?_,?_⟩
  · intro u lo hi
    have d := m u
    rw [ite_eq_left ⟨lo,hi⟩] at d
    have a : w (left t) ≠ w u := fun h => lo.ne (first _ h.symm).symm
    have b : w (right t) ≠ w u := fun h => hi.ne (last _ h.symm)
    constructor
    · rcases d.1 with h|⟨h,n⟩
      · exact .inl h
      exact .inr ⟨h,sum_four _ _ _ _ ne
        (fun g => ij.ne (first _ g.symm).symm) a
        (fun g => jl.ne (last _ g.symm)) b (e.injective.ne n)⟩
    have sum : w u + v u = diff e t :=
      sum_four _ _ _ _ ne a (e.injective.ne d.2.2.1).symm b
        (e.injective.ne d.2.2.2).symm (e.injective.ne d.2.1).symm
    change v u = w u + _
    rw [← sum,← add_assoc,ink_twice,zero_add]
  intro u h
  have d := m u
  rw [ite_eq_right h] at d
  exact congrArg e d

theorem Pulse.nonzero (h : Pulse w v i j l a) : a ≠ 0 := by
  intro zero
  have same := (ink_zero _ _).mp (h.ink.trans zero)
  exact (h.ij.trans h.jl).ne (h.last i same)

theorem Pulse.apart (h : Pulse w v i j l a) : w i ≠ w j ∧ w i ≠ w j + a := by
  refine ⟨fun eq => h.ij.ne (h.first _ eq.symm).symm,fun eq => ?_⟩
  apply h.jl.ne
  apply h.last
  have same := congrArg (· + a) eq
  rw [← h.ink,← add_assoc (w i),ink_twice,zero_add,add_assoc (w j),ink_twice,add_zero] at same
  exact same.symm

end Ten


end
end FourColor.Augment.Local.Port.Dual
