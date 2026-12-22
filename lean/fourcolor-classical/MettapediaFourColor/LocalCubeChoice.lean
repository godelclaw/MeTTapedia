import MettapediaFourColor.LocalCubeLock
import MettapediaFourColor.LocalGrow

/-!
# An easier maximum cut on the same dodecahedron

For fixed signs one can grow any prescribed larger legal matching
strictly, one edge per move. The key distinction is whether the compulsory
matching at the chosen cut extends to a perfect one.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Dod
open TwoCellCycleObstruction

def other (x : V) : F2 := if x ∈ ([1,3,6,9,10,12,14,15,17,19] : List V) then 1 else 0

def mate : V → V := ![1,0,6,19,5,4,2,8,7,10,9,18,13,12,15,14,17,16,11,3]

theorem other_peak : Peak graph other :=
  upper other [(3,19),(4,5),(7,8),(9,10),(11,18),(14,15)] rfl (by decide +kernel)

theorem inverse : ∀ i, mate (mate i) = i := by decide +kernel

def finish : SimpleGraph V where
  Adj i j := mate i = j
  symm := ⟨fun i j e => e ▸ inverse i⟩
  loopless := ⟨by change ∀ i, mate i ≠ i; decide +kernel⟩

theorem done : ∀ i, ¬Free finish i := fun i f => f (mate i) rfl

theorem path : State graph finish other := by
  constructor
  · have sub : ∀ i, graph.Adj i (mate i) := by decide +kernel
    intro i j e
    change mate i = j at e
    exact e ▸ sub i
  · intro i j k e f
    exact (show mate i = j from e).symm.trans f
  intro i j a n h
  have t : ∀ z ∈ cables, other z.1 = other z.2 → mate z.1 = z.2 := by decide +kernel
  obtain ⟨w,r,e⟩ := List.mem_map.mp (listed _ _ a)
  change s(w.1, w.2) = s(i, j) at e
  rcases Sym2.eq_iff.mp e with ⟨b,c⟩|⟨b,c⟩
  · subst i j
    exact n (t w r h)
  subst i j
  exact n (Adj.symm (G := finish) (t w r h.symm))

theorem cheap (g : Geometry graph) :
    StrictPath (Both graph 1 1) (now (base (other_peak.stable g))) (now path) :=
  grow _ _ (forced path)

end Dod
end
end FourColor.Augment.Local
