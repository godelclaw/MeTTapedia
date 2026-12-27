import MettapediaFourColor.LocalPortFixedClose
import MettapediaFourColor.LocalPortArcRestore

/-!
# Close the path at the colour retained on a single petal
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
variable {n s : ℕ} (O : Layout n (s + 2))

def exposed :=
  someOf (next 0 0) fun c =>
  someOf (next c 0) fun a => segment O c a (n + 4) 0

theorem exposed_sound : Sound (Arc.Ready O) (exposed O) := by
  intro w hw h
  simp only [exposed,seen_some,next,List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨c,⟨hc,_⟩,a,⟨_,ha⟩,m⟩ := h
  obtain ⟨x,l,r,chain⟩ := read_segment O hw c a (n + 4) 0 m
  have t : x (Arc.last n).val = 0 := r
  apply stop
  refine ⟨c,fun i => x i.val,t.trans hw.1.symm,?_⟩
  intro i
  by_cases e : i = Arc.last n
  · subst i
    dsimp only
    rw [Arc.last_step,t]
    exact ⟨hc.symm,fun z => ha (l.symm.trans z.symm),fun ne => (ne rfl).elim⟩
  obtain ⟨h₁,h₂,h₃⟩ := chain i.val (Arc.earlier e)
  rw [show (i.val : Fin (n + 5)) = i by simp] at h₃
  have v : (i+1).val = i.val + 1 := by rw [Fin.val_add_one,ite_eq_right e]
  exact ⟨h₁,fun z => h₂ (z.trans (congrArg x v)),fun _ => h₃⟩

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
