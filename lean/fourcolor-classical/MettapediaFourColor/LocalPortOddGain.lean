import MettapediaFourColor.LocalPortOddFinish

/-!
# An alternative at every boundary of the odd components

Fix an actual one-gap state. If there is no gain, every edge on
the common boundary can receive the defect by one component change
on the doubly opened sphere. Compute the next available chords on
the resulting field. For every joint choice the second-round
obstruction is a component of nonzero demand.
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

variable {t : Ink} {E U : Finset (Sym2 V)}


include sphere g in
theorem separated_of_stall (st : Stage D A a m) (state : Narrow G r W)
    (stall : ¬∃ q, Better G r q) : ¬ (traceEdges D A).Reachable m.fst m.snd := by
  intro path
  obtain ⟨_,h⟩ := (finish_iff sphere g st).mpr path
  exact stall (gain_of_tait g state (Chamber.colour sphere g h))

include sphere g in
theorem relocate (st : Stage D A a m) (p₀ : atMark D (paint A a c) m)
    (state : Narrow G r W) (stall : ¬∃ q, Better G r q)
    (ne : m.edge ≠ n.edge) (common : across (traceEdges D A) m n) :
    ∃ c', Vertex.Step (gap D m n) (paint A a c) (paint A a c') ∧
      Stage D A a n ∧ atMark D (paint A a c') n ∧
      Single G n.fst n.snd (Clock.diff (Cap.side D (paint A a c'))) := by
  have sep := separated_of_stall sphere g st state stall
  obtain ⟨c',eq,valid⟩ := on_cut sphere g st sep p₀
    ((cut_iff sphere g st sep p₀ ne).mpr common)
  have path := exchange_step (D := D) (p := paint A a c) (m := m) (n := n)
  rw [eq] at path
  exact ⟨c',path,⟨st.fixed,away_of_paint sphere st.fixed valid,
    (boundary_iff st.near sep).mpr common⟩,valid,field_at sphere g valid⟩

include g in
theorem second_obstruction (state : Narrow G r W)
    (stall : ¬∃ q, Better G r q) (e : Requests G f t E h)
    (b : Ink) (nz : b ≠ 0) : ¬Phase.Balanced (tracks G h b)
      (amount G (Phase.holes b h)) := by
  intro clear
  obtain ⟨_,path⟩ := (Phase.route_holes g).mpr clear
  exact stall (gain_of_tait g state (Phase.colour g e.1.1 nz path))

include sphere g in
theorem after_move (st : Stage D A a m) (p₀ : atMark D (paint A a c) m)
    (state : Residual G (around D) r W) (stall : ¬∃ q, Better G r q)
    (ne : m.edge ≠ n.edge) (common : across (traceEdges D A) m n) :
    ∃ c' t, Vertex.Step (gap D m n) (paint A a c) (paint A a c') ∧
      Stage D A a n ∧ atMark D (paint A a c') n ∧ t ≠ 0 ∧
      let k := Clock.diff (Cap.side D (paint A a c'))
      Single G n.fst n.snd k ∧ 2 ≤ (chords G k t).card ∧
      (reserveFaces D n).card ≤ 6 * (chords G k t).card ∧
      ∀ E ⊆ chords G k t, (∃ h, Requests G k t E h) ∧
        ∀ h, Requests G k t E h → ∀ b : Ink, b ≠ 0 →
          ¬Phase.Balanced (tracks G h b) (amount G (Phase.holes b h)) := by
  obtain ⟨c',path,next,valid,s⟩ := relocate sphere g st p₀ state.narrow stall ne common
  obtain ⟨t,nz,two,many,all⟩ := supplied_subsets (m := n) sphere g s
  exact ⟨c',t,path,next,valid,nz,s,two,many,fun E sub =>
    ⟨all E sub,fun _ e => second_obstruction g state.narrow stall e⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
