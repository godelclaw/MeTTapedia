import MettapediaFourColor.StraightPalette

/-!
# The three paths rule out every repair using one split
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

theorem sealed (ok : Vertex.Proper H p) (e : s.Paired p) (aligned : s.Aligned p)
    (link : s.Links p) (valid : Vertex.Proper H q) (shift : Within p q d)
    (nz : d ≠ 0) : ¬s.Fill q := by
  rintro ⟨a,y,ne,au,av,az,aw,yu,yj,yb,yk,yv⟩
  have uz : p s.u ≠ p s.z := e.1.symm ▸ ok s.vz
  have uw := (ok s.wu).symm
  have zw := ok s.zw
  have bz := aligned.1
  have jw := aligned.2
  have kw := e.2.symm.trans jw
  have tri : d = p s.u + p s.z ∨ d = p s.u + p s.w ∨ d = p s.z + p s.w :=
    (show ∀ x b c i : Ink, x ≠ b → x ≠ c → b ≠ c → i ≠ 0 →
      i = x+b ∨ i = x+c ∨ i = b+c by decide +kernel) _ _ _ _ uz uw zw nz
  rcases tri with h|h|h <;> subst d
  · have l := shift.blocks av az (valid s.vz) (by rw [e.1])
    rw [← e.1] at l
    have r : y ≠ p s.u ∧ y ≠ p s.z := by
      rcases link.endpt with path|path
      · have diff := shift.preserve valid path
        have sep : q s.u ≠ q s.b := by
          intro h
          rw [h,ink_twice,bz] at diff
          exact uz ((ink_zero _ _).mp diff.symm).symm
        exact bz ▸ shift.blocks yu yb sep (by rw [bz])
      have diff := shift.preserve valid path
      have sep : q s.v ≠ q s.b := by
        intro h
        rw [h,ink_twice,bz,← e.1] at diff
        exact uz ((ink_zero _ _).mp diff.symm).symm
      have t := shift.blocks yv yb sep (by rw [bz,← e.1])
      rwa [bz,← e.1] at t
    have yw : y ≠ q s.w := by
      rcases link.outer with hit|hit
      · exact fun h => yj (h.trans (shift.transfer valid hit jw.symm))
      exact fun h => yk (h.trans (shift.transfer valid hit kw.symm))
    have other := outside uw.symm zw.symm uz (shift s.w)
    exact exclude ne aw yw l.1 r.1 l.2 r.2 other.1 other.2 uz
  · have l := shift.blocks au aw (valid s.wu).symm rfl
    have r := shift.blocks yu yj (valid s.uj) (by rw [jw])
    rw [jw] at r
    have same := shift.transfer valid link.across bz
    have other := outside uz.symm zw uw (shift s.z)
    exact exclude ne az (same ▸ yb) l.1 r.1 l.2 r.2 other.1 other.2 uw
  · have l := shift.blocks az aw (valid s.zw) rfl
    have r := shift.blocks yb yj (valid s.jb).symm (by rw [bz,jw])
    rw [bz,jw] at r
    have other := outside uz uw zw (shift s.u)
    exact exclude ne au yu l.1 r.1 l.2 r.2 other.1 other.2 zw

theorem quick_of_within (ok : Vertex.Proper H p) (e : s.Paired p)
    (valid : Vertex.Proper H q) (shift : Within p q d) (nz : d ≠ 0)
    (h : s.Fill q) : s.Quick p := by
  by_contra stuck
  rcases obstruction ok e (fun f => stuck (.inl f)) with a|a
  · exact sealed ok e a (links ok e a stuck) valid shift nz h
  have steps := links ok (mirror_paired e) a (fun k => stuck (mirror_quick k))
  exact sealed ok (mirror_paired e) a steps valid shift nz (s.flip_fill.mpr h)

end Window

end
end FourColor.Augment.Local.Straight
