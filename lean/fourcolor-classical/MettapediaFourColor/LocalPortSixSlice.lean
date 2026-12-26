import MettapediaFourColor.LocalPortSixField
import MettapediaFourColor.LocalPortPairing

/-!
# Removing the boundary edges of one colour

Keep all the spokes of the chosen colour and its entire matching
farther out. At a boundary vertex the only eligible edge is its spoke.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Moment.Six (PairAt)

namespace Cycle

def slice (D : Data G) (u : Face D) (f : Sym2 V → Ink) (a : Ink) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Border D u s(x,y) ∧ f s(x,y) = a
  symm := by
    refine ⟨fun x y h => ⟨h.1.symm,?_⟩⟩
    rw [Sym2.eq_swap]
    exact h.2
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {x y : V} {a : Ink}

theorem clear_of_off (off : ¬present D u x) : ¬ Border D u s(x,y) := by
  rintro ⟨e,h,t⟩
  rcases Sym2.eq_iff.mp h with e|e
  · exact off (e.1 ▸ (endpoints t).1)
  exact off (e.2 ▸ (endpoints t).2)

theorem inside_of_off (onrim : left D m = u) (off : ¬present D u x) :
    Interior m.fst m.snd x :=
  ⟨fun h => off (h.symm ▸ (endpoints onrim).1),fun h => off (h.symm ▸ (endpoints onrim).2)⟩

include sphere g in
theorem only_spoke (onrim : left D m = u) (e : G.Adj m.snd y)
    (outside : ¬Border D u s(m.snd,y)) : y = (spoke D m).snd := by
  have r := around_rho D sphere g
  have a := m.adj.symm
  have b := r.three g a
  rcases list_three g a (r.near a) (r.near (r.near a)) (r.away a).symm
    b.1.symm b.2.1.symm _ e with eq|eq|eq
  · exact (outside ⟨m,by rw [eq,Sym2.eq_swap]; rfl,onrim⟩).elim
  · apply False.elim
    apply outside
    refine ⟨advance D m,?_,(advance_left m).trans onrim⟩
    change s((advance D m).fst,(advance D m).snd) = _
    rw [(ends m).1,(ends m).2,eq]
  exact eq

include g in
theorem slice_meet (onrim : left D m = u) (s : Opened G m.fst m.snd f)
    (nz : a ≠ 0) (off : ¬present D u x) : ∃ y, (slice D u f a).Adj x y := by
  obtain ⟨y,e,t⟩ := s.hit g (inside_of_off onrim off) nz
  exact ⟨y,e,clear_of_off off,t⟩

include sphere g in
theorem slice_pair (onrim : left D m = u) (s : Opened G m.fst m.snd f)
    (a : Ink) : PairingChange G (slice D u f a) := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro x y z b c
  by_cases on : present D u x
  · obtain ⟨e,t,rfl⟩ := on
    exact (only_spoke sphere g t b.1 b.2.1).trans (only_spoke sphere g t c.1 c.2.1).symm
  exact Classical.byContradiction fun ne =>
    s.proper g (inside_of_off onrim on) b.1 c.1 ne (b.2.2.trans c.2.2.symm)

end Cycle

end
end FourColor.Augment.Local.Port.Dual
