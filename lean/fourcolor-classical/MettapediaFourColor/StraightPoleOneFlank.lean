import MettapediaFourColor.StraightPoleSpend

/-!
# Help for bare pentagons when a flank has degree five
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
theorem one_flank (cov : Covered G) (dz : G.degree z = 6) (za : G.Adj z a)
    (ha : 7 ≤ G.degree a) (zp : G.Adj z p) (ap : G.Adj a p)
    (dp : G.degree p = 5) : (nearBare G z).card ≤ 1 := by
  by_contra! h
  obtain ⟨x,y,m,n,ne⟩ := Finset.one_lt_card_iff.mp h
  let e : G.Dart := ⟨(z,a),za⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  let v : Fin 6 → W := WheelNeighborhood.neighbor R e
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zp
  have corner : C 0 k := (cyc _ _).mp ap
  have site {r} (mem : r ∈ nearBare G z) : ∃ i : Fin 6, r = v i ∧ i ≠ 0 ∧ ¬C 0 i ∧ ¬C k i := by
    obtain ⟨hp,w⟩ := near_iff.mp mem
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz w
    refine ⟨i,rfl,?_,fun t => hp.2 ⟨a,((cyc 0 i).mpr t).symm,ha⟩,?_⟩
    · rintro rfl
      have d : G.degree a = 5 := hp.1
      omega
    intro t
    have := bare_hex geo cov hp.1 hp.2 ((cyc k i).mpr t).symm
    omega
  obtain ⟨i,rfl,ui,ci,ki⟩ := site m
  obtain ⟨j,rfl,uj,cj,kj⟩ := site n
  have rule : ∀ i j k : Fin 6, C 0 k → i ≠ 0 → j ≠ 0 → ¬C 0 i → ¬C 0 j →
      ¬C k i → ¬C k j → i ≠ j → C i j := by
    unfold C N
    decide +kernel
  have hp := (near_iff.mp m).1
  have adj := (cyc i j).mpr (rule i j k corner ui uj ci cj ki kj (fun t => ne (congrArg v t)))
  have d := bare_hex geo cov hp.1 hp.2 adj
  exact (by decide : (5 : ℕ) ≠ 6) ((near_iff.mp n).1.1.symm.trans d)

end
end FourColor.Augment.Local.Straight.Surround
