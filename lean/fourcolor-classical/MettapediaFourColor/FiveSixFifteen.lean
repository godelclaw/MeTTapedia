import MettapediaFourColor.TwoRingPalette
import MettapediaFourColor.SmallFiveSixBase

/-!
# A size-fifteen original needs no recursive colouring premise

Unless all vertices have a six-valent neighbour, take one with an
all-five rim. A five-valent hub uses the closed cap or the shore proof.
A six-valent hub supplies two even rings and leaves at most two vertices.
The missing alternative is excluded by the overlap estimate.
-/
namespace FourColor.FiveSixFifteen
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere TwoRingPalette
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def alternate (i : Index 1) : Fin 2 := ⟨i.val % 2,by omega⟩

private theorem proper : ∀ i j : Index 1, (cycleGraph 6).Adj i j →
    alternate i ≠ alternate j := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (d : G.Dart) (arity : G.degree d.fst = 1 + 5)
  (five : ∀ i : Index 1, G.degree (PuncturedStarReturns.rim rotation d i) = 5)

local notation "tri" => (EulerianDartGeometry.triangular rotation.toRotationSystem
  (EulerianSphere.ofSimple rotation sphere))
local notation "A" => PuncturedStarReturns.rim rotation d (n := 1)
local notation "B" => FiveRimAnnulus.boundary rotation d sphere.cyclic arity tri
local notation "U" => outside d.fst A B

omit [DecidableEq V] in
include degrees in
private theorem low (x : V) : 5 ≤ G.degree x := by rcases degrees x with h | h <;> omega

include five degrees in
theorem extend_tail (tail : (G.induce (U : Set V)).Coloring (Fin 2)) :
    ∃ c : G.Coloring (Fin 4), ∀ v : ↥U, c v.val = encode (.inl (tail v)) := by
  refine TwoRingPalette.extend G d.fst A B alternate ?_ ?_ ?_ ?_ tail
  · intro i j e
    exact proper i j ((PuncturedStarGeometry.supplied rotation d sphere arity
      (low degrees) five i j).mp e)
  · intro i j e
    exact proper i j ((FiveRimOuterGeometry.boundary_adj rotation d sphere.cyclic arity tri
      five sphere (low degrees) (fun v _ => degrees v) i j).mp e)
  · intro i edge
    obtain ⟨j,same⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity edge
    exact FiveRimAnnulus.boundary_ne_rim rotation d sphere.cyclic arity tri five sphere
      (low degrees) i j same.symm
  · intro i x hx edge
    obtain ⟨hub,first,second⟩ := mem_outside.mp hx
    rcases FiveRimAnnulus.neighbours rotation d sphere.cyclic arity tri five i x edge with
      h | h | h | h | h
    · exact first _ h.symm
    · exact hub h
    · exact first _ h.symm
    · exact second _ h.symm
    · exact second _ h.symm

include sphere degrees five arity in
theorem two_left (small : Fintype.card V ≤ 15) : G.Colorable 4 := by
  have count : (U).card = Fintype.card V - (2 * Fintype.card (Index 1) + 1) :=
    TwoRingPalette.count
      (WheelNeighborhood.neighbor_injective rotation d sphere.cyclic arity (by decide))
      (FiveRimAnnulus.boundary_injective rotation d sphere.cyclic arity tri five sphere
        (low degrees) (fun v _ => degrees v))
      (fun i => (WheelNeighborhood.adjacent rotation d i).ne.symm)
      (FiveRimAnnulus.boundary_ne_hub rotation d sphere.cyclic arity tri five)
      (FiveRimAnnulus.boundary_ne_rim rotation d sphere.cyclic arity tri five sphere
        (low degrees))
  have room : Fintype.card ↥U ≤ Fintype.card (Fin 2) := by
    rw [Fintype.card_coe,count,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  let tail : (G.induce (U : Set V)).Coloring (Fin 2) :=
    .mk f fun e => f.injective.ne e.ne
  obtain ⟨c,_⟩ := extend_tail rotation sphere degrees d arity five tail
  exact ⟨c⟩

include sphere degrees in
theorem supplied (small : Fintype.card V ≤ 15) :
    ∃ v, ∀ w, G.Adj v w → G.degree w = 5 := by
  by_contra! none
  have contact (v : V) : ∃ w, G.Adj v w ∧ G.degree w = 6 := by
    obtain ⟨w,e,other⟩ := none v
    exact ⟨w,e,(degrees w).resolve_left other⟩
  have bound := (FiveSixCoverage.contact_bounds rotation sphere degrees contact).1
  omega

include sphere degrees in
theorem colourable (small : Fintype.card V ≤ 15) : G.Colorable 4 := by
  obtain ⟨v,rim⟩ := supplied rotation sphere degrees small
  rcases degrees v with h | h
  · exact FiveRimSaturation.colourable rotation sphere degrees v h rim
  · obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
    let a : G.Dart := ⟨(v,w),e⟩
    exact two_left rotation sphere degrees a h
      (fun i => rim _ (WheelNeighborhood.adjacent rotation a i)) small

end
end FourColor.FiveSixFifteen
