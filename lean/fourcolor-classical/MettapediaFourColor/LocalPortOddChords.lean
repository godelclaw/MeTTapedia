import MettapediaFourColor.LocalPortOddJoint

/-!
# Each offer supplies an independently usable chord

Change the value of the proposing face. A restricted edge can see
that change only if it is the proposed edge itself.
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
theorem offered_switch (o : Offer D f (left D n) n) (name : f n.edge = t) :
    ∃ h, Switch G f t {n.edge} h := by
  let δ : Face D → Ink := fun i => if i = left D n then t else 0
  have b (i) : Phase.Bit t (δ i) := by unfold δ; split <;> simp [Phase.Bit]
  refine ⟨_,Dual.conservation D sphere g δ,?_,?_⟩
  · intro l
    rw [diff_at]
    exact (b _).add (b _)
  have only (l : G.Dart) (bit : Phase.Bit t (f l.edge)) (ne : l.edge ≠ n.edge) :
      left D l ≠ left D n := by
    intro eq
    exact ne (o.solo l eq ((bit.resolve_left (o.clean l eq)).trans name.symm))
  intro l bit
  rw [diff_at]
  simp only [Finset.mem_singleton]
  by_cases eq : l.edge = n.edge
  · rw [ite_eq_left eq]
    have apart : left D n ≠ left D n.symm := (link sphere n).ne
    rcases (dart_edge_eq_iff l n).mp eq with e|e <;> simp [e,δ,apart.symm]
  rw [ite_eq_right eq]
  have rev := only l.symm (by simpa using bit) (by simpa using eq)
  simp [δ,only l bit eq,rev]

include sphere g in
theorem offered_chords : choices D f t ⊆ chords G f t := by
  intro e he
  obtain ⟨n,o,name,rfl⟩ := chosen.mp he
  have nz : t ≠ 0 := name.symm.trans_ne (o.clean n rfl)
  exact chord_mem.mpr ⟨n,name,(switch_iff g n nz).mp (offered_switch sphere g o name),rfl⟩

include sphere g in
theorem many_chords (h : Single G m.fst m.snd f) :
    ∃ t : Ink, t ≠ 0 ∧ 2 ≤ (chords G f t).card ∧
      (reserveFaces D m).card ≤ 6 * (chords G f t).card := by
  obtain ⟨t,z,s,r⟩ := common_direction (m := m) sphere g h
  have c := Finset.card_le_card (offered_chords (f := f) (t := t) sphere g)
  exact ⟨t,z,s.trans c,r.trans (Nat.mul_le_mul_left _ c)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
