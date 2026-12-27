import MettapediaFourColor.LocalPortParallelLegal

/-!
# Generating the initial mask from the five petal constraints
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def next (c a : Ink) := palette.filter (fun b => decide (b ≠ c ∧ b ≠ a))

def sector (L : Layout 0 k) (i : Fin 5) (b : Ink) :=
  away k (someOf (List.finRange (L.width i+1)) fun j => cell (L.slot i j.val) b)

def seed (L : Layout 0 k) :=
  someOf palette fun c =>
  someOf (next c c) fun a =>
  someOf (next c a) fun b =>
  someOf (next c b) fun d =>
  someOf (next c d) fun e =>
  someOf (next c e) fun f =>
    if f = a then 0 else
      sector L 0 a &&& sector L 1 b &&& sector L 2 d &&& sector L 3 e &&& sector L 4 f

theorem read_sector (w : Word k) (hw : w 0 = 0) (L : Layout 0 k) (i : Fin 5) (b : Ink) :
    Read (sector L i b) w ↔ ∀ r : Fin (L.width i+1), b ≠ w (L.slot i r.val) := by
  simp [sector,read_away,read_some,read_cell w hw,ne_eq,eq_comm]

theorem seed_sound (L : Layout 0 k) : Sound L.Ready (seed L) := by
  intro w hw h
  simp only [seed,read_some,next,List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨c,a,⟨ac,_⟩,b,⟨bc,ba⟩,d,⟨dc,db⟩,e,⟨ec,ed⟩,f,⟨fc,fe⟩,h⟩ := h
  by_cases fa : f = a
  · simp [fa,Read] at h
  rw [ite_eq_right fa] at h
  simp only [read_and,read_sector w hw] at h
  obtain ⟨⟨⟨⟨a',b'⟩,d'⟩,e'⟩,f'⟩ := h
  refine stop ⟨c,![a,b,d,e,f],?_⟩
  intro i
  change Fin 5 at i
  fin_cases i
  · exact ⟨ac,Ne.symm ba,a'⟩
  · exact ⟨bc,Ne.symm db,b'⟩
  · exact ⟨dc,Ne.symm ed,d'⟩
  · exact ⟨ec,Ne.symm fe,e'⟩
  exact ⟨fc,fa,f'⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel
