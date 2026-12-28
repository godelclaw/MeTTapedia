import MettapediaFourColor.StraightPoleTen

/-!
# At most two bare pentagons use one hexagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


include geo in
theorem near_two (cov : Covered G) (dz : G.degree z = 6) (za : G.Adj z a)
    (ha : 7 ≤ G.degree a) : (nearBare G z).card ≤ 2 := by
  by_cases few : (nearBare G z).card ≤ 1
  · omega
  obtain ⟨p,q,m,n,ne⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge few)
  let e : G.Dart := ⟨(z,a),za⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  let v : Fin 6 → W := WheelNeighborhood.neighbor R e
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  have site {r} (mem : r ∈ nearBare G z) : ∃ i : Fin 6, r = v i ∧ i ≠ 0 ∧ ¬C 0 i := by
    obtain ⟨hp,h⟩ := near_iff.mp mem
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz h
    refine ⟨i,rfl,?_,fun t => hp.2 ⟨a,((cyc 0 i).mpr t).symm,ha⟩⟩
    rintro rfl
    have d : G.degree a = 5 := hp.1
    omega
  have sep {i j : Fin 6} (m : v i ∈ nearBare G z) (n : v j ∈ nearBare G z) : ¬C i j := by
    intro t
    have hp := (near_iff.mp m).1
    have d := bare_hex geo cov hp.1 hp.2 ((cyc i j).mpr t)
    exact (by decide : (5 : ℕ) ≠ 6) ((near_iff.mp n).1.1.symm.trans d)
  obtain ⟨i,rfl,ui,ci⟩ := site m
  obtain ⟨j,rfl,uj,cj⟩ := site n
  have rule : ∀ i j k : Fin 6, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j →
      ¬C 0 i → ¬C 0 j → ¬C 0 k → ¬C i j → ¬C i k → ¬C j k → k = i ∨ k = j := by
    unfold C N
    decide +kernel
  have sub : nearBare G z ⊆ {v i, v j} := by
    intro r h
    obtain ⟨k,rfl,uk,ck⟩ := site h
    rcases rule i j k ui uj uk (fun t => ne (congrArg v t)) ci cj ck
        (sep m n) (sep m h) (sep n h) with rfl|rfl <;> simp
  exact (Finset.card_le_card sub).trans (by simp [ne])

end
end FourColor.Augment.Local.Straight.Surround
