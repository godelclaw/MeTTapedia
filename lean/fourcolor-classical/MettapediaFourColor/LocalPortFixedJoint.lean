import MettapediaFourColor.LocalPortFixedPass

/-!
# Two independent choices of side and a common legal move
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def answer (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  let v := pass (places i j s.2.1 s.2.2) s.2.1 s.2.2 m
  v ||| pass (places i j 0 s.1) 0 s.1 (m ||| v)

theorem unchanged (a : Ink) : Legal a id :=
  ⟨fun _ => .inl rfl,fun _ _ _ h => (h rfl).elim⟩

omit [NeZero k] in
theorem adjust_legal (i j : Fin (k + 1)) (a b t : Ink)
    (h : Legal t (tau a b)) (u : Bool) : Legal t (op i j a b u) := by
  by_cases e : shore i j a b u = true
  · rwa [show op i j a b u = tau a b by funext x; simp [op,e]]
  rw [show op i j a b u = id by funext x; simp [op,e]]
  exact unchanged t

omit [NeZero k] in
theorem combine (i j : Fin (k + 1)) (a b c : Ink)
    (h : Legal a (tau 0 a)) (r : Legal a (tau b c))
    (p : Legal a (tau b c ∘ tau 0 a)) (u : Bool) :
    Legal a (op i j b c u ∘ op i j 0 a u) := by
  by_cases e : shore i j 0 a u = true
  · rw [show op i j 0 a u = tau 0 a by funext x; simp [op,e]]
    by_cases q : shore i j b c u = true
    · rwa [show op i j b c u = tau b c by funext x; simp [op,q]]
    rwa [show op i j b c u = id by funext x; simp [op,q],Function.id_comp]
  rw [show op i j 0 a u = id by funext x; simp [op,e],Function.comp_id]
  exact adjust_legal _ _ _ _ _ r _

theorem answer_sound {w : Word (k + 1)} (hw : Anchored w) {s : Axis} (h : s ∈ axes)
    {i j : Fin (k + 1)} (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    {m : ℕ} (yes : Seen (answer s i j m) w) :
    ∃ t, Anchored t ∧ Seen m t ∧ Dual.Fits w t s.1 i j i j := by
  obtain ⟨_,u,v,l,r,b⟩ := pairs s h
  obtain ⟨ok,good⟩ := safe_pairs hw s h hi hj
  have zero := keep hw i j _ _ ok
  rw [answer,seen_or,seen_pass hw i j v good,seen_pass hw i j u ok,seen_or,
    seen_pass zero i j v good] at yes
  rcases yes with m|m|m
  · exact ⟨_,keep hw _ _ _ _ good,m,fits_by_side _ _ _ _ (adjust_legal i j _ _ _ r)⟩
  · exact ⟨_,zero,m,fits_by_side _ _ _ _ (adjust_legal i j _ _ _ l)⟩
  exact ⟨_,keep zero _ _ _ _ good,m,fits_by_side w i j _ (combine i j _ _ _ l r b)⟩

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
