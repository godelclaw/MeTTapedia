import MettapediaFourColor.LocalPortFixedLegal

/-!
# A six-petal filling with two named seam positions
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

def strip (L : Layout 1 (k + 1)) (i : Fin 6) (b : Ink) :=
  away k (someOf (List.finRange (L.width i+1)) fun j => mark (L.slot i j.val) b)

def hexSeed (L : Layout 1 (k + 1)) :=
  someOf palette fun c =>
  someOf (next c c) fun a =>
  someOf (next c a) fun b =>
  someOf (next c b) fun d =>
  someOf (next c d) fun e =>
  someOf (next c e) fun f =>
  someOf (next c f) fun g =>
    if g = a then 0 else
      strip L 0 a &&& strip L 1 b &&& strip L 2 d &&&
      strip L 3 e &&& strip L 4 f &&& strip L 5 g

theorem seen_strip (w : Word (k + 1)) (hw : Anchored w)
    (L : Layout 1 (k + 1)) (i : Fin 6) (b : Ink) :
    Seen (strip L i b) w ↔ ∀ r : Fin (L.width i+1), b ≠ w (L.slot i r.val) := by
  simp [strip,seen_away,seen_some,seen_mark hw,ne_eq,eq_comm]

theorem hex_sound (L : Layout 1 (k + 1)) : Sound L.Ready (hexSeed L) := by
  intro w hw h
  simp only [hexSeed,seen_some,next,List.mem_filter,decide_eq_true_eq,contains,true_and] at h
  obtain ⟨c,a,⟨ac,_⟩,b,⟨bc,ba⟩,d,⟨dc,db⟩,e,⟨ec,ed⟩,f,⟨fc,fe⟩,g,⟨gc,gf⟩,h⟩ := h
  by_cases ga : g = a
  · simp [ga,Seen,Read] at h
  rw [ite_eq_right ga] at h
  simp only [seen_and,seen_strip w hw] at h
  obtain ⟨⟨⟨⟨⟨a',b'⟩,d'⟩,e'⟩,f'⟩,g'⟩ := h
  refine stop ⟨c,![a,b,d,e,f,g],?_⟩
  intro i
  change Fin 6 at i
  fin_cases i
  · exact ⟨ac,Ne.symm ba,a'⟩
  · exact ⟨bc,Ne.symm db,b'⟩
  · exact ⟨dc,Ne.symm ed,d'⟩
  · exact ⟨ec,Ne.symm fe,e'⟩
  · exact ⟨fc,Ne.symm gf,f'⟩
  exact ⟨gc,ga,g'⟩

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
