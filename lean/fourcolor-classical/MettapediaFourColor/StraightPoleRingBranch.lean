import MettapediaFourColor.StraightPoleForest

/-!
# Every label around a pentagon missing the large faces is a branching face
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- In a cyclic list of five labels with distance-two collisions
excluded, each block of identical labels has length one or two.
The two neighbouring blocks always have distinct labels. -/
theorem ring_branch [DecidableEq W] (z : Fin 5 → W) (large : ∀ i, 7 ≤ G.degree (z i))
    (skip : ∀ i, z i ≠ z (i + 2))
    (step : ∀ i, z i ≠ z (i + 1) → PartnerOf G (z i) (z (i + 1))) :
    ClosedSet G (Finset.univ.image z) := by
  classical
  have mem (j : Fin 5) : z j ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ _)
  let P := fun t => ∃ a b, PartnerOf G t a ∧ PartnerOf G t b ∧ a ≠ b ∧
    a ∈ Finset.univ.image z ∧ b ∈ Finset.univ.image z
  have cycle (j : Fin 5) :
      j + 4 + 1 = j ∧ j + 1 + 1 = j + 2 ∧ j + 4 + 2 = j + 1 ∧ j + 2 + 2 = j + 4 := by
    fin_cases j <;> decide
  have double (j) (same : z j = z (j + 1)) : P (z j) := by
    obtain ⟨a,b,c,d⟩ := cycle j
    have l := skip (j + 4)
    have r := skip j
    have t := skip (j + 2)
    rw [c,← same] at l
    rw [d] at t
    have left := step (j + 4)
    have right := step (j + 1)
    rw [a] at left
    rw [b,← same] at right
    exact ⟨_,_,(left l).back (large _),right r,t.symm,mem _,mem _⟩
  refine ⟨⟨_,mem 0⟩,?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  refine ⟨large i,show P (z i) from ?_⟩
  by_cases a : z i = z (i + 1)
  · exact double _ a
  obtain ⟨u,_,v,_⟩ := cycle i
  have ne := skip (i + 4)
  rw [v] at ne
  by_cases b : z (i + 4) = z i
  · have t := double (i + 4) (by rwa [u])
    rwa [b] at t
  have t := step (i + 4)
  rw [u] at t
  exact ⟨_,_,(t b).back (large _),step i a,ne,mem _,mem _⟩

theorem touching [Finite W] (geo : WheelGeometricDomain.Data R) (cov : Covered G)
    (short : NoShort G) (five : G.degree x = 5) : Touch G x := by
  classical
  by_contra bare
  obtain ⟨z,t,skip,link⟩ := ring geo cov five bare
  apply short (Finset.univ.image z) (Finset.card_image_le.trans (by simp))
  apply ring_branch z (fun i => (t i).1) skip
  intro i ne
  obtain ⟨a,b,l,m,n⟩ := link i
  exact ⟨ne,(t _).1,.cons l (.cons m (.cons n .nil)),by simp⟩

end
end FourColor.Augment.Local.Straight.Surround
