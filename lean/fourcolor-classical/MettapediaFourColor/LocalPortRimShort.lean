import MettapediaFourColor.LocalPortRimTransport
import MettapediaFourColor.LocalPortProlong

/-!
# Shortening a boundary on both sides of a restoration
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

open Fin.NatCast
variable {l : ℕ} [NeZero l] {Q : Word l → Prop}
  (I : Insertion k l)

/-- In an actual tracked exterior the projected word is proper.
The two incident gaps survive shortening without a subdivision. -/
structure Flanks (I : Insertion k l) (j : Fin k) : Prop where
  left : I.pos (j-1) = I.pos j - 1
  right : I.pos (j+1) = I.pos j + 1

omit [NeZero k] [NeZero l] in
theorem put_read (v : Word l) (c : Ink) :
    put (I.pos j) c v ∘ I.pos = put j c (v ∘ I.pos) := by
  funext i
  simp [put,I.mono.injective.eq_iff]

theorem Flanks.project (f : Flanks I j) {v : Word l} (c : Ink)
    (h : Proper (v ∘ I.pos)) (old : Proper (put (I.pos j) c v)) :
    Proper (put j c (v ∘ I.pos)) := by
  intro i
  rw [← put_read]
  by_cases a : i = j
  · subst i
    simpa only [Function.comp_apply,f.right] using old (I.pos j)
  by_cases b : i+1 = j
  · have l : I.pos i = I.pos j - 1 := by rw [← f.left,← b,add_sub_cancel_right]
    simp only [Function.comp_apply,b,l]
    simpa only [sub_add_cancel] using old (I.pos j - 1)
  simpa only [put,Function.comp_apply,I.mono.injective.eq_iff,ite_eq_right a,ite_eq_right b] using h i

def Guarded (j : Fin k) (P : Word k → Prop) (w : Word k) :=
  Proper w → Lift j (Reaches P) w

theorem Flanks.restore (f : Flanks I j) (erase : ∀ v, Q v → P (v ∘ I.pos))
    (v : Word l) (ok : Lift (I.pos j) (Reaches Q) v) :
    Guarded j P (v ∘ I.pos) := by
  obtain ⟨c,ne,h,tail⟩ := ok
  intro good
  refine ⟨c,ne,f.project I c good h,?_⟩
  rw [← put_read]
  exact I.reach erase h tail

theorem Flanks.shorten (f : Flanks I j) (erase : ∀ v, Q v → P (v ∘ I.pos))
    (law : ∀ v, Proper v → Reaches (Lift (I.pos j) (Reaches Q)) v) :
    ∀ w, Proper w → Reaches (Guarded j P) w :=
  I.shorter (f.restore I erase) law

end
end FourColor.Augment.Local.Port.Dual.RimStep
