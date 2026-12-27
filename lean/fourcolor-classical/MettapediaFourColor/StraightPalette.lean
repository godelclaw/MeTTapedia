import MettapediaFourColor.StraightThreePaths

/-!
# Following one fixed split of the palette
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

namespace Window
variable {s : Window H}

/-- Each vertex keeps its pair of colours. No restriction on the
number of changed vertices or on which components are changed. -/
def Within (p q : V → Ink) (d : Ink) := ∀ v, q v = p v ∨ q v = p v + d

def Walk (H : SimpleGraph V) (p q : V → Ink) (d : Ink) :=
  Relation.ReflTransGen (fun f g => ∃ t, g = Vertex.flip H f d t) p q

theorem walk (ok : Vertex.Proper H p) (h : Walk H p q d) :
    Vertex.Proper H q ∧ Within p q d := by
  induction h with
  | refl => exact ⟨ok,fun _ => .inl rfl⟩
  | @tail x y _ step ih =>
    obtain ⟨t,rfl⟩ := step
    refine ⟨Vertex.flip_proper ih.1,fun v => ?_⟩
    unfold Vertex.flip
    split
    · rcases ih.2 v with e|e
      · exact .inr (congrArg (· + d) e)
      exact .inl (by rw [e,add_assoc,ink_twice,add_zero])
    exact ih.2 v

theorem Within.preserve (shift : Within p q d) (ok : Vertex.Proper H q)
    {t r : V} (h : (Vertex.chains H p d).Reachable t r) :
    q t + q r = p t + p r := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rw [ink_twice,ink_twice]
  | @tail i j _ e ih =>
    have step : q i + q j = p i + p j := by
      exact (show ∀ x y v w t : Ink, x + y = t → (v = x ∨ v = x+t) → (w = y ∨ w = y+t) →
          v ≠ w → v + w = x + y by decide +kernel)
        _ _ _ _ d e.2 (shift _) (shift _) (ok e.1)
    have cancel (a b c : Ink) : a+b+(b+c) = a+c := by
      rw [← add_assoc,add_assoc a b b,ink_twice,add_zero]
    rw [← cancel (q t) (q i),ih,step,cancel]

theorem Within.transfer (shift : Within p q d) (ok : Vertex.Proper H q)
    {t r : V} (h : (Vertex.chains H p d).Reachable t r)
    (e : p t = p r) : q t = q r :=
  (ink_zero _ _).mp ((shift.preserve ok h).trans ((ink_zero _ _).mpr e))

theorem Within.blocks (shift : Within p q d) {x y : V} {a : Ink}
    (l : a ≠ q x) (r : a ≠ q y) (o : q x ≠ q y) (link : p x + p y = d) :
    a ≠ p x ∧ a ≠ p y := by
  exact (show ∀ u v i j z : Ink, (i = u ∨ i = u+(u+v)) → (j = v ∨ j = v+(u+v)) →
    z ≠ i → z ≠ j → i ≠ j → z ≠ u ∧ z ≠ v by decide +kernel)
    _ _ _ _ _ (link.symm ▸ shift x) (link.symm ▸ shift y) l r o

theorem exclude {a y x u v : Ink} (two : a ≠ y) (ax : a ≠ x) (yx : y ≠ x)
    (au : a ≠ u) (yu : y ≠ u) (av : a ≠ v) (yv : y ≠ v)
    (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v) : False :=
  two ((show ∀ a y x u v : Ink, a ≠ x → y ≠ x → a ≠ u → y ≠ u → a ≠ v → y ≠ v →
    x ≠ u → x ≠ v → u ≠ v → a = y by decide +kernel) _ _ _ _ _ ax yx au yu av yv xu xv uv)

theorem outside {a b c x : Ink} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x = a ∨ x = a + (b + c)) : x ≠ b ∧ x ≠ c :=
  (show ∀ a b c x : Ink, a ≠ b → a ≠ c → b ≠ c → (x = a ∨ x = a + (b + c)) →
    x ≠ b ∧ x ≠ c by decide +kernel) _ _ _ _ ab ac bc h

end Window

end
end FourColor.Augment.Local.Straight
