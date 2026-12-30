import MettapediaFourColor.LocalPortSpinRead

/-!
# Carrying a path to the pole through every inserted band
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

def middle (a : Seam) : Cellar := ⟨a.val,by omega⟩
def post (a : Seam) := a.val % 3 = 0

/- The extra site on each column has the colour of the distant pole. -/
set_option maxRecDepth 8192 in
theorem posts : ∀ i (a : Seam), a.val % 3 = 0 →
    line strip (bandColour i) (face i (baseEnd a) + capInk) (start a) (later (middle a)) ∧
    line strip (bandColour i) (face i (baseEnd a) + capInk) (later (middle a))
      (later (cellEnd a)) :=
  by decide +kernel

theorem climb (h : Bounds H) (i : Fin 4) (a : Seam) (side : post a) (k : Fin (n + 1)) :
    (Vertex.chains H (before i) (face i (baseEnd a) + capInk)).Reachable
      (foot (baseEnd a)) (seam k a) := by
  induction k using Fin.induction with
  | zero => exact .rfl
  | succ k ih =>
    obtain ⟨p,q⟩ := posts i a side
    have e := ((h.on_band i k).step p).reachable.trans ((h.on_band i k).step q).reachable
    rw [at_start,at_later] at e
    rw [seam_next]
    exact ih.trans e

theorem via_pole (h : Bounds H) (i : Fin 4) (a : Seam) (side : post a)
    {s : Ink} (eq : face i (baseEnd a) + capInk = s) :
    (Vertex.chains H (before i) s).Reachable (foot (baseEnd a)) pole := by
  subst s
  apply (climb h i a side (Fin.last n)).trans
  apply Adj.reachable
  refine ⟨h.on_cap _,?_⟩
  rw [seam_colour]
  rfl

theorem via (h : Bounds H) (i : Fin 4) (a b : Seam)
    {s : Ink} (ok : post a ∧ post b ∧ face i (baseEnd a) + capInk = s ∧
      face i (baseEnd b) + capInk = s) :
    (Vertex.chains H (before i) s).Reachable (foot (baseEnd a)) (foot (baseEnd b)) :=
  (via_pole h i a ok.1 ok.2.2.1).trans (via_pole h i b ok.2.1 ok.2.2.2).symm

end
end FourColor.Augment.Local.Port.Vertex.Spin
