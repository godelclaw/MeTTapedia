import MettapediaFourColor.LocalPortInterval
import MettapediaFourColor.LocalCapMeeting

/-!
# An opening with any number of ports

Take a connected patch of the cubic sphere. Index the cut darts
from inside to outside, in their boundary order, with at most one
external edge at each patch vertex. Only the internal edges are
discarded. A colour change on the boundary is then a nonzero vertex
sum at exactly the corresponding port.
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

variable {k : ℕ} [NeZero k] {S : V → Prop} {d : Fin k → G.Dart} {i j : Fin k}

def Outside (D : Data G) (S : V → Prop) : SimpleGraph (Face D) where
  Adj u v := u ≠ v ∧ ∃ d : G.Dart, ¬ (S d.fst ∧ S d.snd) ∧ left D d = u ∧ outer D d = v
  symm := by
    constructor
    rintro u v ⟨ne,d,b,rfl,rfl⟩
    exact ⟨ne.symm,d.symm,fun h => b h.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure PortRing (D : Data G) (S : V → Prop) (d : Fin k → G.Dart) : Prop where
  root : ∀ i, S (d i).fst
  tip : ∀ i, ¬ S (d i).snd
  one : Function.Injective fun i => (d i).fst
  onto : ∀ e : G.Dart, S e.fst → ¬ S e.snd → ∃ i, d i = e
  across : ∀ i j, (Cap.inside G S).Reachable (d i).fst (d j).fst
  order : ∀ i, outer D (d i) = left D (d (i+1))

include sphere in
theorem outside_link {e : G.Dart} (cut : ¬ (S e.fst ∧ S e.snd)) :
    (Outside D S).Adj (left D e) (outer D e) :=
  ⟨BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere e,e,cut,rfl,rfl⟩

def zeroPatch (D : Data G) (S : V → Prop) (p : Face D → Ink) : Sym2 V → Ink :=
  Sym2.lift ⟨fun x y => if S x ∧ S y then 0 else Clock.diff (Cap.side D p) s(x,y),
    fun x y => by dsimp only; simp only [Sym2.eq_swap (a := x),and_comm]⟩

theorem zeroPatch_read (i j : V) :
    zeroPatch D S p s(i,j) = if S i ∧ S j then 0 else Clock.diff (Cap.side D p) s(i,j) := rfl

theorem zeroPatch_off (p : Face D → Ink) (e : G.Dart) (keep : ¬ (S e.fst ∧ S e.snd)) :
    zeroPatch D S p e.edge = p (left D e) + p (outer D e) :=
  (ite_eq_right keep).trans (diff_at D p e)

namespace PortRing

variable (b : PortRing D S d)
include b

theorem unique (y : V) (ne : y ≠ (d i).snd)
    (a : G.Adj (d i).fst y) : S y := by
  by_contra h
  obtain ⟨j,t⟩ := b.onto ⟨(_,y),a⟩ (b.root i) h
  have eq : j = i := b.one (by change (d j).fst = (d i).fst; rw [t])
  subst j
  exact ne (congrArg (fun e : G.Dart => e.snd) t).symm

theorem at_port (g : Geometry G) (p : Face D → Ink) (i : Fin k) :
    amount G (zeroPatch D S p) (d i).fst =
      p (left D (d i)) + p (left D (d (i+1))) := by
  obtain ⟨x,y,u,v,hx,hy,c⟩ := arms g (d i).adj
  rw [amount_at g (d i).adj u v hx hy c]
  have z {j} (h : G.Adj (d i).fst j) (e : (d i).snd ≠ j) :
      zeroPatch D S p s((d i).fst,j) = 0 := by
    rw [zeroPatch_read,ite_eq_left ⟨b.root i,b.unique j e.symm h⟩]
  rw [z u hx,z v hy,add_zero,add_zero,← b.order]
  exact zeroPatch_off _ (d i) (fun h => b.tip i h.2)

include sphere in
theorem find_port (g : Geometry G) {x : V} (nz : amount G (zeroPatch D S p) x ≠ 0) :
    ∃ i, (d i).fst = x := by
  obtain ⟨y,z,w,yz,yw,zw,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans
      ((degree_instance_independent x _ _).trans (g.cubic x)))
  have mem (r) : G.Adj x r ↔ r ∈ ({y,z,w} : Finset V) := by rw [← mem_neighborFinset,t]
  have a := (mem y).mpr (by simp)
  have f := (mem z).mpr (by simp)
  have h := (mem w).mpr (by simp)
  rw [amount_at g a f h yz yw zw,zeroPatch_read,zeroPatch_read,zeroPatch_read] at nz
  by_cases sx : S x
  · by_contra! no
    have same {j} (r : G.Adj x j) : S j := by
      by_contra m
      obtain ⟨i,e⟩ := b.onto ⟨(x,j),r⟩ sx m
      exact no i (congrArg (fun e : G.Dart => e.fst) e)
    simp [sx,same a,same f,same h] at nz
  simp only [sx,false_and,ite_false] at nz
  exact (nz (conservation D sphere g p x y z w a f h yz yw zw)).elim

end PortRing

end
end FourColor.Augment.Local.Port.Dual
