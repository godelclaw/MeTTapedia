import MettapediaFourColor.LocalPortOddChords

/-!
# The largest independently selectable set

A single fixed direction gives a sharp distinction. Some requests
can be made in arbitrary combinations. Others can be made only
together, and therefore are absent from this largest set.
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


def Requests (G : SimpleGraph V) (f : Sym2 V → Ink) (t : Ink)
    (E : Finset (Sym2 V)) (h : Sym2 V → Ink) : Prop :=
  Phase.Layer G t f h ∧ ∀ l : G.Dart, h l.edge = 0 ↔ f l.edge = 0 ∨ l.edge ∈ E

omit [Fintype V] [DecidableRel G.Adj] in
theorem Requests.switch (z : Boundary G f 0) (r : Requests G f t E h)
    (names : ∀ e ∈ E, f e = t) :
    Switch G f t E (f+h) := by
  refine ⟨((Phase.layer_edges z).mp r.1).1,fun j => r.1.2 j.adj,?_⟩
  intro l bit
  rw [Pi.add_apply]
  by_cases e : l.edge ∈ E
  · rw [ite_eq_left e,(r.2 l).mpr (.inr e),names _ e,add_zero]
  rw [ite_eq_right e]
  rcases bit with d|d
  · rw [(r.2 l).mpr (.inl d),d,add_zero]
  rcases r.1.2 l.adj with a|a
  · exact a
  have b : f l.edge + h l.edge = t := a
  have q : h l.edge = 0 := add_left_cancel (b.trans ((add_zero _).trans d).symm)
  rw [((r.2 l).mp q).resolve_right e,q,zero_add]

include g in
theorem arbitrary_subsets (z : Boundary G f 0) (nz : t ≠ 0)
    (names : ∀ e ∈ U, ∃ n : G.Dart, f n.edge = t ∧ n.edge = e) :
    (∀ E ⊆ U, ∃ h, Requests G f t E h) ↔ U ⊆ chords G f t := by
  constructor
  · intro all e he
    obtain ⟨n,name,rfl⟩ := names _ he
    obtain ⟨h,r⟩ := all {n.edge} (Finset.singleton_subset_iff.mpr he)
    apply chord_mem.mpr
    refine ⟨n,name,(switch_iff g n nz).mp ⟨_,r.switch z ?_⟩,rfl⟩
    exact fun e eq => (Finset.mem_singleton.mp eq).symm ▸ name
  intro sub E es
  obtain ⟨h,w⟩ := switch_all g nz (es.trans sub)
  exact ⟨_,w.layer z,w.zeros (es.trans sub)⟩

include sphere g in
theorem supplied_subsets (h : Single G m.fst m.snd f) :
    ∃ t : Ink, t ≠ 0 ∧ 2 ≤ (chords G f t).card ∧
      (reserveFaces D m).card ≤ 6 * (chords G f t).card ∧
      ∀ E ⊆ chords G f t, ∃ k, Requests G f t E k := by
  obtain ⟨t,nz,two,many⟩ := many_chords (m := m) sphere g h
  refine ⟨t,nz,two,many,?_⟩
  intro E sub
  obtain ⟨k,w⟩ := switch_all g nz sub
  exact ⟨_,w.layer h.sum,w.zeros sub⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
