import MettapediaFourColor.LocalPortTernaryMark

/-!
# The two compatible replies and their joint action in edge coordinates
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

def answer (s : Axis) (i j : Fin (k+1)) (m : ℕ) :=
  let v := pass s i j s.2.1 s.2.2 m
  v ||| pass s i j 0 s.1 (m ||| v)

theorem answer_sound {w : Word (k+1)} (hw : Fixed.Anchored w) (pw : Proper w)
    {s : Axis} (h : s ∈ axes)
    {i j : Fin (k+1)} (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    {m : ℕ} (yes : Seen (answer s i j m) w) :
    ∃ t, Fixed.Anchored t ∧ Proper t ∧ Seen m t ∧ Dual.Fits w t s.1 i j i j := by
  obtain ⟨_,_,_,l,r,b⟩ := pairs s h
  obtain ⟨ok,good⟩ := Fixed.safe_pairs hw s h hi hj
  have zero := Fixed.keep hw i j _ _ ok
  have low : Half s 0 s.1 := ⟨h,.inl ⟨rfl,rfl⟩⟩
  have high : Half s s.2.1 s.2.2 := ⟨h,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨new,e⟩ := onArc_proper low pw hi hj
  have left : Turn (Fixed.onArc i j 0 s.1 w) s.1 i := by rw [Turn,e,e]; exact hi
  have right : Turn (Fixed.onArc i j 0 s.1 w) s.1 j := by rw [Turn,e,e]; exact hj
  rw [answer,seen_or,read_pass high hw.1 pw hi hj,read_pass low hw.1 pw hi hj,
    seen_or,read_pass high zero.1 new left right] at yes
  rcases yes with m|m|m
  · exact ⟨_,Fixed.keep hw _ _ _ _ good,(onArc_proper high pw hi hj).1,m,
      Fixed.fits_by_side _ _ _ _ (Fixed.adjust_legal i j _ _ _ r)⟩
  · exact ⟨_,zero,new,m,Fixed.fits_by_side _ _ _ _ (Fixed.adjust_legal i j _ _ _ l)⟩
  exact ⟨_,Fixed.keep zero _ _ _ _ good,(onArc_proper high new left right).1,m,
    Fixed.fits_by_side w i j _ (Fixed.combine i j _ _ _ l r b)⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
