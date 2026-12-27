import MettapediaFourColor.LocalPortFixedChain

/-!
# Closing a path around the wheel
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

open Fin.NatCast
variable {n : ℕ} (L : Layout n (k + 1))

omit [NeZero k] in
theorem close_chain {w : Word (k + 1)} {a c : Ink}
    (chain : Chain L w c a (n + 5) a) : L.Ready w := by
  obtain ⟨x,left,right,h⟩ := chain
  refine ⟨c,fun i => x i.val,?_⟩
  intro i
  obtain ⟨u,v,z⟩ := h i.val i.isLt
  have t : (i.val : Fin (n+5)) = i := by simp
  rw [t] at z
  have link : x (i+1).val = x (i.val + 1) := by
    rw [Fin.val_add_one]
    split
    · rename_i e
      rw [left]
      have r : i.val + 1 = n + 5 := by rw [e,Fin.val_last]
      rw [r,right]
    rfl
  exact ⟨u,fun e => v (e.trans link),z⟩

theorem fitting_sound : Sound L.Ready (fitting L) := by
  intro w hw h
  simp only [fitting,seen_some] at h
  obtain ⟨c,_,a,_,path⟩ := h
  exact stop (close_chain L (read_segment L hw c a (n + 5) a path))

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
