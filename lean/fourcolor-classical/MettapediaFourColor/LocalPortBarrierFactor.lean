import MettapediaFourColor.LocalPortBarrierOmit

/-!
# An opening at the marked pair

Keep two edges at each surviving vertex. The omitted edge is chosen
by one matching for the entire exterior. No parity or colourability
assumption is needed to obtain this factor.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {M : SimpleGraph V}

def factor (K M : SimpleGraph V) (w : Fin 6 ↪ V) : SimpleGraph V where
  Adj i j := K.Adj i j ∧ i ∉ ends w ∧ ¬ omitted M w i j
  symm := by
    constructor
    rintro i j ⟨e,a,b⟩
    refine ⟨e.symm,fun h => b (.inl h),?_⟩
    rintro (t|c|f)
    · exact a t
    · exact b (.inr (.inl (c.elim (fun h => .inr h.symm) (fun h => .inl h.symm))))
    exact b (.inr (.inr f.symm))
  loopless := ⟨fun _ h => h.1.ne rfl⟩

include g in
theorem Exterior.deg (m : Exterior K M w) (h : Hex K w) (i : V) :
    (factor K M w).degree i = if i = w 0 ∨ i = w 5 then 0 else 2 := by
  classical
  by_cases p : i ∈ ends w
  · simp only [mem_ends.mp p,↓reduceIte]
    refine Nat.eq_zero_of_not_pos fun pos => ?_
    obtain ⟨j,e⟩ := (degree_pos_iff_exists_adj _ _).mp pos
    exact e.2.1 p
  simp only [mt mem_ends.mpr p,↓reduceIte]
  obtain ⟨j,⟨e,t⟩,unique⟩ := m.one g h (x := i)
  have eq : (factor K M w).neighborFinset i = (K.neighborFinset i).erase j := by
    ext k
    simp only [mem_neighborFinset,Finset.mem_erase]
    exact ⟨fun l => ⟨fun q => l.2.2 (q.symm ▸ t),l.1⟩,
      fun l => ⟨l.2,p,fun u => l.1 (unique k ⟨l.2,u⟩)⟩⟩
  rw [← card_neighborFinset_eq_degree,eq,
    Finset.card_erase_of_mem ((K.mem_neighborFinset _ _).mpr e),degree g]

include g in
theorem Exterior.opening (m : Exterior K M w) (h : Hex K w) :
    Opening K (factor K M w) w := by
  refine ⟨fun _ _ e => e.1,?_,⟨h.ab,?_,?_⟩,⟨h.cd,?_,?_⟩,
    h.xa,h.bc,h.dy,h.yx,fun e => e.2.2 (.inr (.inl (.inl ⟨rfl,rfl⟩)))⟩
  · intro i
    rw [m.deg g h]
    by_cases t : i = w 0 ∨ i = w 5 <;> simp only [t,↓reduceIte]
  · simp [w.injective.eq_iff]
  · have no : ¬ M.Adj (w 1) (w 2) := fun e => m.out e (h.rim _)
    simp [omitted,crosses,w.injective.eq_iff,no]
  · simp [w.injective.eq_iff]
  have no : ¬ M.Adj (w 3) (w 4) := fun e => m.out e (h.rim _)
  simp [omitted,crosses,w.injective.eq_iff,no]

include sphere g in
theorem Marked.supply (internal : CubicDualInternallySixConnected K) (h : Marked D w) :
    ∃ M, Exterior K M w ∧ Opening K (factor K M w) w := by
  obtain ⟨M,m⟩ := lift_matching (h.matching g sphere internal)
  exact ⟨M,m,m.opening g h.toHex⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
