import MettapediaFourColor.NativeRimCut
import MettapediaFourColor.CurvatureSixStarSupply

/-!
# A six at distance two from a unique seven

A chordless heptagonal link cannot have only fives just beyond it.
Under that assumption the dual has no small cyclic cut. This makes the
owned exterior slots distinct. Each spoke accounts for two fives, either
one on the rim and one outside it, or both outside it. Euler permits thirteen.
-/
namespace FourColor.HeptagonalShell

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading ExceptionalCoreOrientation ExceptionalOverlap
open CurvatureSixStarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rot : Data G)
  (sph : SphericalSixStarSupply.Sphere G rot) (d : G.Dart)
  (seven : G.degree d.fst = 7)
  (profile : ∀ x, x ≠ d.fst → G.degree x = 5 ∨ G.degree x = 6)

include sph seven profile in
theorem thirteen : (fives G).card = 13 := by
  have minDeg (x : V) : 5 ≤ G.degree x := by
    by_cases h : x = d.fst
    · rw [h,seven]; decide
    · rcases profile x h with a|a <;> omega
  have only : high G = {d.fst} := by
    ext x
    by_cases h : x = d.fst
    · simp [high,h,seven]
    · have lt : G.degree x < 7 := by rcases profile x h with a|a <;> omega
      simp [high,h,not_le.mpr lt]
  rw [fives_eq_of_curvature G minDeg (SphericalSixStarSupply.curvature G rot sph)]
  simp [negativeCurvature,only,seven]

include sph seven profile in
theorem second_six (pure : ∀ i j : Fin 7, G.Adj (WheelNeighborhood.neighbor rot d i)
    (WheelNeighborhood.neighbor rot d j) → j = i - 1 ∨ j = i + 1) :
    ∃ a b, G.Adj d.fst a ∧ G.Adj a b ∧ b ≠ d.fst ∧ ¬ G.Adj d.fst b ∧ G.degree b = 6 := by
  by_contra! deny
  have outer (a b : V) (ca : G.Adj d.fst a) (ab : G.Adj a b)
      (bc : b ≠ d.fst) (far : ¬ G.Adj d.fst b) : G.degree b = 5 :=
    (profile b bc).resolve_right (deny a b ca ab bc far)
  have arity : G.degree d.fst = 2 + 5 := seven
  have localFace (a b : V) (ca : G.Adj d.fst a) (cb : G.Adj d.fst b) (ab : G.Adj a b) :
      Corner rot d.fst a b ∨ Corner rot d.fst b a := by
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers rot d sph.cyclic arity ca
    obtain ⟨j,rfl⟩ := WheelNeighborhood.covers rot d sph.cyclic arity cb
    rcases pure i j ab with eq|eq
    · right
      have step : i = j + 1 := by rw [eq,sub_add_cancel]
      have h := hub_corner rot d sph.cyclic arity j
      rw [← step] at h
      exact h
    · subst j
      exact Or.inl (hub_corner rot d sph.cyclic arity i)
  have cyc := NativeRimCut.heptagonal rot sph d.fst seven profile localFace outer
  have low (x : V) : 3 ≤ G.degree x := by
    by_cases h : x = d.fst
    · rw [h,seven]; decide
    · rcases profile x h with a|a <;> omega
  have face : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      Corner rot x y z ∨ Corner rot x z y :=
    fun _ _ _ => NativeFaceCorners.triangle_facial_of_cyclic_five rot sph low cyc
  have tri : Triangular rot := fun v => EulerianDartGeometry.triangular rot.toRotationSystem
    (EulerianSphere.ofSimple rot sph) v
  have inj := boundary_injective rot d sph.cyclic arity tri face
    (fun _ _ _ _ => NativeFourCycleChord.four_cycle_chord_of_cyclic_five rot sph low cyc)
  let Z := (Finset.univ : Finset (Index 2)).filter (fun i => G.degree (petal rot d i) = 5)
  let A := Z.image (petal rot d)
  let B := Finset.univ.image (boundary rot d sph.cyclic arity tri)
  have sizeA : A.card = Z.card :=
    Finset.card_image_of_injective _ (petal_injective rot d sph.cyclic arity)
  have sizeB : B.card = Nat.card (Port rot d (n := 2)) := by
    simp only [B,Finset.card_image_of_injective _ inj,Finset.card_univ,Nat.card_eq_fintype_card]
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x h k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,_,eq⟩ := Finset.mem_image.mp k
    exact boundary_ne_petal rot d sph.cyclic arity tri face p i eq
  have subset : A ∪ B ⊆ fives G := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact outer _ _ (petal_adjacent rot d p.1) (boundary_adjacent rot d sph.cyclic arity tri p)
        (boundary_ne_hub rot d sph.cyclic arity tri p)
        (hub_not_adj_boundary rot d sph.cyclic arity tri face p)
  have count := Finset.card_le_card subset
  have z : Z.card = ∑ i : Index 2, if G.degree (petal rot d i) = 5 then (1:ℕ) else 0 := by
    simp [Z]
  rw [Finset.card_union_of_disjoint disjoint, sizeA, sizeB, z, port_card,
    ← Finset.sum_add_distrib, thirteen rot sph d seven profile] at count
  have two (i : Index 2) : (if G.degree (petal rot d i) = 5 then 1 else 0) +
      (G.degree (petal rot d i) - 4) = 2 := by
    have := profile _ (petal_adjacent rot d i).ne.symm
    split <;> omega
  simp [two,Index] at count

end
end FourColor.HeptagonalShell
