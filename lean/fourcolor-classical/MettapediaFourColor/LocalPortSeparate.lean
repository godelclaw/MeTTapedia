import MettapediaFourColor.LocalPortFaceClass
import MettapediaFourColor.LocalPortForced

/-!
# Detecting actual connections by a single interval

If a mask distinguishes two rim positions, so does one of the
matched intervals. This gives a criterion for membership in the
same component and rules out crossings, even when the four selected
positions are far apart on the rim.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


variable (disk : PlanarCuts H z)
include disk

theorem distinguish {t : Fin k → F2} (yes : Allows H p a z t) (diff : t i ≠ t l) :
    ∃ x y, Pair H p a z x y ∧ ¬(between x y i ↔ between x y l) := by
  induction t using WellFounded.induction (measure (fun b : Fin k → F2 => (marks b).card)).wf with
  | _ t ih =>
    obtain ⟨x,c⟩ : ∃ x, changes t x := by
      by_contra! h
      exact diff ((constant h i).symm.trans (constant h l))
    obtain ⟨y,s,pair,sep,pos,less⟩ := disk.peel yes c
    by_cases eq : between x y i ↔ between x y l
    · refine ih _ less (yes.add (disk.restrict sep)) ?_
      have same : s (z i) = s (z l) := (show ∀ x y : F2, (x ≠ 0 ↔ y ≠ 0) → x = y
        by decide +kernel) _ _ ((pos i).trans (eq.trans (pos l).symm))
      rwa [Pi.add_apply,Pi.add_apply,Function.comp_apply,Function.comp_apply,same,ne_eq,
        add_left_inj,← ne_eq]
    exact ⟨x,y,pair,eq⟩

theorem connected_iff (ok : Vertex.Proper H p) (nz : a ≠ 0) :
    (Vertex.chains H p a).Reachable (z i) (z l) ↔
      ∀ x y, Pair H p a z x y → (between x y i ↔ between x y l) := by
  constructor
  · rintro e x y ⟨_,f,h,b⟩
    rw [← b,← b,(show Flat H p a f from h).reach e]
  intro all
  by_contra h
  have sep := same_select ok nz (z i)
  have diff : (select H p a (z i) ∘ z) i ≠ (select H p a (z i) ∘ z) l := by
    rw [Function.comp_apply,Function.comp_apply,mark,select,ite_eq_right h]
    decide
  obtain ⟨x,y,pair,cross⟩ := disk.distinguish (disk.restrict sep) diff
  exact cross (all _ _ pair)

theorem no_cross (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (ij : i < j) (jl : j < l) (lr : l < r)
    (il : (Vertex.chains H p a).Reachable (z i) (z l))
    (jr : (Vertex.chains H p a).Reachable (z j) (z r)) :
    (Vertex.chains H p a).Reachable (z i) (z j) := by
  apply (disk.connected_iff ok nz).mpr
  intro x y pair
  have u := (disk.connected_iff ok nz).mp il x y pair
  have v := (disk.connected_iff ok nz).mp jr x y pair
  unfold between at *
  omega

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
