import MettapediaFourColor.LocalPortBarrierFigure

/-!
# The two cut estimates on the actual boundaries

For the hexagon use the three alternate vertices that miss the
specified port. On the octagon use a subset avoiding that port,
counting the central chord as well as the eight outer edges.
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


variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {v : Fin 8 ↪ V} {u : Fin 6 ↪ V} {R : V → V → V}

abbrev index6 : Fin 6 ↪ Fin 6 := Function.Embedding.refl _
abbrev index8 : Fin 6 ↪ Fin 8 :=
  ⟨![1,2,3,7,6,5],by
    intro i j
    exact (by decide : ∀ i j : Fin 6, (![1,2,3,7,6,5] : Fin 6 → Fin 8) i =
      (![1,2,3,7,6,5] : Fin 6 → Fin 8) j → i = j) i j⟩

abbrev chord8 : Fin 8 → Fin 8 := ![4,1,2,3,0,5,6,7]
abbrev net6 := sides even6 odd6 id
abbrev net8 := sides even8 odd8 chord8

abbrev avoid6 (i : Fin 6) : Finset (Fin 6) :=
  if i.val % 2 = 0 then {1,3,5} else {0,2,4}

abbrev avoid8 : Fin 6 → Finset (Fin 8) :=
  ![{0,2,3,5,7},{1,3,5,7},{1,2,4,6,7},{0,2,3,5,6},{1,3,5,7},{1,3,4,6,7}]

theorem cut6 : ∀ i, index6 i ∉ avoid6 i ∧ 9 ≤ bill net6 (avoid6 i) := by
  intro i
  fin_cases i <;> decide +kernel

theorem cut8 : ∀ i, index8 i ∉ avoid8 i ∧ 11 ≤ bill net8 (avoid8 i) := by
  intro i
  fin_cases i <;> decide +kernel

include g in
theorem Hex.shape (internal : CubicDualInternallySixConnected K) (size : 20 ≤ Fintype.card V)
    (h : Hex K w) : ∃ u, Figure K w index6 u net6 ∧ cost K (rimSet w) ≤ 6 := by
  have b := h.boundary
  have ring := b.left.ring b.right b.distinct
  have cap := ring.bound g (Finset.empty_subset _)
    ⟨by simp,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  rw [rim_card,Finset.card_empty,Nat.sub_zero] at cap
  have nil : rimSet w \ rimSet (index6.trans w) = ∅ := by
    exact Finset.sdiff_self _
  obtain ⟨u,r⟩ := port_supply g internal (W := rimSet w) (p := index6.trans w)
    (by rw [rim_card]) (by rw [Finset.card_compl,rim_card]; omega) ring
    (Finset.Subset.refl _) (by rw [nil]; exact ⟨by simp,fun _ _ h =>
      (Finset.notMem_empty _ h).elim⟩)
  refine ⟨u,figure (c := id) g b r ?_ ?_ ?_,cap⟩
  · intro i e
    exact (e rfl).elim
  · intro i e
    exact (e rfl).elim
  exact fun i _ => ⟨i,rfl⟩

include g in
theorem Joined.shape (internal : CubicDualInternallySixConnected K) (size : 20 ≤ Fintype.card V)
    (h : Joined K R v) : ∃ u, Figure K v index8 u net8 ∧ cost K (rimSet v) ≤ 6 := by
  have b := h.boundary
  have ring := b.left.ring b.right b.distinct
  have sub : rimSet (index8.trans v) ⊆ rimSet v := by
    intro x m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact on_rim v (index8 i)
  have incl : rimSet v \ rimSet (index8.trans v) ⊆ ({v 0,v 4} : Finset V) := by
    intro x m
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    have test : ∀ j : Fin 8, j = 0 ∨ j = 4 ∨ ∃ k, index8 k = j := by decide
    rcases test i with rfl|rfl|⟨k,rfl⟩
    · simp
    · simp
    exact (d (on_rim (index8.trans v) k)).elim
  have safe := (h.shield g).shrink incl (Finset.Subset.refl _)
  have cap := ring.bound g Finset.sdiff_subset safe
  rw [Finset.card_sdiff_of_subset sub,rim_card,rim_card] at cap
  obtain ⟨u,r⟩ := port_supply g internal (by rw [rim_card]; decide)
    (by rw [Finset.card_compl,rim_card]; omega) ring sub safe
  refine ⟨u,figure (c := chord8) g b r ?_ (by decide) (by decide),cap⟩
  intro i ne
  have test : ∀ i, chord8 i ≠ i → i = 0 ∨ i = 4 := by decide
  rcases test i ne with rfl|rfl
  · exact h.top.mi.symm
  exact h.top.mi

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
