import MettapediaFourColor.LocalPortRegionSites

/-!
# Compressing common failures to two circuit tests

Take a matching at a split opening and any family of other perfect
matchings. If one demand defeats all of them, one of the two specific
circuits at the opening defeats all of them. The same circuit works
across the entire family, including matchings with other openings.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {q : Face D → Ink} {N : SimpleGraph V}

include sphere g in
theorem Flat.transport (m : Local.Full K M) (s : Flat D M p)
    (r : (K \ M).Reachable x i) : loadAt D M p x = loadAt D M p i := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => rfl
  | tail _ a ih => exact ih.trans (carry sphere g m s a)

include sphere g in
theorem Flat.retain (m : Local.Full K M) (s : Flat D M p)
    (lit : loadAt D M p x ≠ 0) (n : Local.Full K N) (a : Flat D N p) :
    KeepsSpokes K M N x := by
  intro i j r e
  obtain ⟨k,b⟩ := n.hit i
  by_cases u : M.Adj i k
  · exact m.unique u e ▸ b
  have v := n.sub b
  exfalso
  apply lit
  rw [s.transport sphere g m r,jump sphere g m s (show (K \ M).Adj i k from ⟨v,u⟩),
    ink_zero]
  exact a.same v b

include sphere g in
theorem primitive (t : Partner K M H x y) (a : Demand D p) (s : Flat D M p) :
    (∀ N, Local.Full K N → Flat D N p → KeepsSpokes K M N x) ∨
    (∀ N, Local.Full K N → Flat D N p → KeepsSpokes K M N y) := by
  by_cases lit : loadAt D M p x ≠ 0
  · exact .inl fun _ => s.retain sphere g t.first lit
  have other : loadAt D M p y ≠ 0 := by
    intro w
    exact a (by rw [at_mark sphere g t s,not_ne_iff.mp lit,w,zero_add])
  exact .inr fun _ => s.retain sphere g t.first other

include sphere g in
theorem common_failure (t : Partner K M H x y) (apart : ¬ (K \ M).Reachable x y)
    (b : Loop D M x p) (c : Loop D M y q) (S : Set (SimpleGraph V))
    (valid : ∀ N ∈ S, Local.Full K N) :
    (∃ r, Demand D r ∧ Flat D M r ∧ ∀ N ∈ S, Flat D N r) ↔
      (∀ N ∈ S, Flat D N p) ∨ (∀ N ∈ S, Flat D N q) := by
  constructor
  · rintro ⟨_,u,f,v⟩
    rcases primitive sphere g t u f with h|h
    · exact .inl fun N e => (b.iff_spokes t.first (valid N e)).mpr (h N (valid N e) (v N e))
    exact .inr fun N e => (c.iff_spokes t.first (valid N e)).mpr (h N (valid N e) (v N e))
  rintro (h|h)
  · exact ⟨p,b.demand sphere g t apart,b.flat,h⟩
  exact ⟨q,c.demand sphere g t.rev (fun h => apart h.symm),c.flat,h⟩

/-- All the demands missed by M are hit by this one N. -/
def Clears (D : Data K) (M N : SimpleGraph V) :=
  ∀ r, Demand D r → Flat D M r → Hits D N r

include sphere g in
theorem clears_iff (t : Partner K M H x y) (apart : ¬ (K \ M).Reachable x y)
    (b : Loop D M x p) (c : Loop D M y q) (n : Local.Full K N) :
    Clears D M N ↔ Hits D N p ∧ Hits D N q := by
  constructor
  · intro h
    exact ⟨h p (b.demand sphere g t apart) b.flat,
      h q (c.demand sphere g t.rev (fun h => apart h.symm)) c.flat⟩
  rintro ⟨i,j⟩ r a s
  apply hits_iff.mpr
  intro f
  rcases primitive sphere g t a s with h|h
  · exact hits_iff.mp i ((b.iff_spokes t.first n).mpr (h N n f))
  exact hits_iff.mp j ((c.iff_spokes t.first n).mpr (h N n f))

include sphere g in
theorem breaks_both (t : Partner K M H x y) (apart : ¬ (K \ M).Reachable x y)
    (n : Local.Full K N) :
    Clears D M N ↔ ¬ KeepsSpokes K M N x ∧ ¬ KeepsSpokes K M N y := by
  obtain ⟨_,b⟩ := loop_exists sphere g t.first x
  obtain ⟨_,c⟩ := loop_exists sphere g t.first y
  rw [clears_iff sphere g t apart b c n,hits_iff,hits_iff,b.iff_spokes t.first n,
    c.iff_spokes t.first n]


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
