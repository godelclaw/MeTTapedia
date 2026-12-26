import MettapediaFourColor.LocalPortOddCount
import MettapediaFourColor.LocalPortPhaseExact

/-!
# An edge that can be opened in isolation

Keep the old zeros. On an edge of the selected value, request either
no change or a new zero. Unconstrained edges may change along a return
path, but must stay nonzero. A singleton request has a solution exactly
when its endpoints lie in one free component.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


variable {t : Ink} {E : Finset (Sym2 V)}

structure Switch (G : SimpleGraph V) (f : Sym2 V → Ink) (t : Ink)
    (E : Finset (Sym2 V)) (h : Sym2 V → Ink) : Prop where
  closed : Boundary G h 0
  bits : ∀ l : G.Dart, Phase.Bit t (h l.edge)
  exactOn : ∀ l : G.Dart, Phase.Bit t (f l.edge) →
    h l.edge = if l.edge ∈ E then t else 0

include g in
theorem switch_iff (n : G.Dart) (nz : t ≠ 0) :
    (∃ h, Switch G f t {n.edge} h) ↔ (tracks G f t).Reachable n.fst n.snd := by
  constructor
  · rintro ⟨h,sw⟩
    apply (Phase.one_iff nz).mp
    apply (Phase.completion g (F := tracks G f t) (fun _ _ h => h.1)
      (pulse_boundary g n.adj t)).mp
    refine ⟨h,sw.closed,?_⟩
    intro i j ij off
    have r : Phase.Bit t (f s(i, j)) := by
      by_cases z : f s(i, j) = 0
      · exact .inl z
      exact .inr (Classical.byContradiction fun ne => off ((on_track ij).mpr ⟨z,ne⟩))
    have q := sw.exactOn ⟨(i,j),ij⟩ r
    simp only [Finset.mem_singleton] at q
    unfold pulse
    apply q.trans
    split <;> split <;> first | rfl | contradiction
  intro path
  obtain ⟨k,w⟩ := thread_of_reachable g (H := tracks G f t)
    (fun _ _ h => h.1) t path
  have b := (pulse_boundary g n.adj t).add w.ends
  have twice : ∀ l : V → Ink, l + l = 0 := fun _ => funext fun _ => ink_twice _
  refine ⟨pulse n.fst n.snd t + k,by simpa only [twice] using b,?_,?_⟩
  · intro l
    apply Phase.Bit.add
    · unfold pulse
      split <;> simp [Phase.Bit]
    exact (w.support l.fst l.snd).imp_right fun z => z.1
  intro l off
  have z : k l.edge = 0 := (w.allowed l.adj).resolve_right fun r =>
    off.elim r.2.1 r.2.2
  simp only [Pi.add_apply,z,add_zero,Finset.mem_singleton,pulse]
  split <;> split <;> first | rfl | contradiction

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
