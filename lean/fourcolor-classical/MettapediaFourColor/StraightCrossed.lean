import MettapediaFourColor.StraightPivot

/-!
# Two forced paths after the first exchange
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

def Joined (s : Window H) (p : V → Ink) :=
  (Vertex.chains H p (p s.u + p s.z)).Reachable s.u s.z

def Back (s : Window H) (p : V → Ink) :=
  (Vertex.chains H p (p s.u + p s.w)).Reachable s.b s.z

/-- On the crossed rim, two paths rule out every split of the palette.
Each path is read in the current exterior. -/
theorem crossed_obstruction (ok : Vertex.Proper H p) (e : s.Crossed p)
    (join : s.Joined p) (back : s.Back p)
    (valid : Vertex.Proper H q) (shift : Within p q d) (nz : d ≠ 0) : ¬s.Fill q := by
  rintro ⟨a,y,ne,au,av,az,aw,yu,yj,yb,yk,yv⟩
  obtain ⟨uk,jv,bz,jw⟩ := e
  have uw := (ok s.wu).symm
  have zw := ok s.zw
  have uz : p s.u ≠ p s.z := by rw [uk,← bz]; exact (ok s.bk).symm
  have tri : d = p s.u + p s.z ∨ d = p s.u + p s.w ∨ d = p s.z + p s.w :=
    (show ∀ x b c i : Ink, x ≠ b → x ≠ c → b ≠ c → i ≠ 0 →
      i = x+b ∨ i = x+c ∨ i = b+c by decide +kernel) _ _ _ _ uz uw zw nz
  rcases tri with h|h|h <;> subst d
  · have sep : q s.u ≠ q s.z := by
      intro h
      have v := shift.preserve valid join
      rw [h,ink_twice] at v
      exact uz ((ink_zero _ _).mp v.symm)
    have l := shift.blocks au az sep rfl
    have r := shift.blocks yk yb (valid s.bk).symm (by rw [uk,bz])
    rw [← uk,bz] at r
    have other := outside uw.symm zw.symm uz (show q s.v = p s.w ∨
        q s.v = p s.w + (p s.u + p s.z) by rw [← jw,jv]; exact shift _)
    exact exclude ne av yv l.1 r.1 l.2 r.2 other.1 other.2 uz
  · have l := shift.blocks au aw (valid s.wu).symm rfl
    have r := shift.blocks yu yj (valid s.uj) (by rw [jw])
    rw [jw] at r
    have same := shift.transfer valid back bz
    have other := outside uz.symm zw uw (shift s.z)
    exact exclude ne az (same ▸ yb) l.1 r.1 l.2 r.2 other.1 other.2 uw
  · have l := shift.blocks az aw (valid s.zw) rfl
    have r := shift.blocks yb yj (valid s.jb).symm (by rw [bz,jw])
    rw [bz,jw] at r
    have other := outside uz uw zw (shift s.u)
    exact exclude ne au yu l.1 r.1 l.2 r.2 other.1 other.2 zw

end Window

end
end FourColor.Augment.Local.Straight
