import MettapediaFourColor.LocalPortTernaryRepair
import MettapediaFourColor.LocalPortArcRestore

/-!
# Ternary exchange sweeps with one arbitrary vertex retained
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

open Fin.NatCast
variable {n s : ℕ} (O : Layout n (s + 2))

def exposed :=
  someOf (Parallel.next 0 0) fun c =>
  someOf (Parallel.next c 0) fun a => segment O c a (n + 4) 0

theorem exposed_sound : Sound (Arc.Ready O) (exposed O) := by
  intro w hw ok h
  simp only [exposed,seen_some,Parallel.next,List.mem_filter,
    decide_eq_true_eq,contains,true_and] at h
  obtain ⟨c,⟨hc,_⟩,a,⟨_,ha⟩,m⟩ := h
  obtain ⟨x,l,r,chain⟩ := read_segment O hw ok c a (n + 4) 0 m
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

theorem exposed_repair (l : List ℕ)
    (test : check (s + 1) (sweep (s + 1) (exposed O) l) = 0) :
    ∀ w, Proper w → Reaches (Arc.Ready O) w :=
  route (sweep_sound l (exposed_sound O)) test

end Ternary

end
end FourColor.Augment.Local.Port.Wheel.Parallel
