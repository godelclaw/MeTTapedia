import MettapediaFourColor.EdgeTurnIslands
import MettapediaFourColor.ExceptionalCoreOrientation

/-!
# Recognising a packing from the unordered triangles
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness
open ExceptionalCoreOrientation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite] (B : Data G)
  (sph : SphericalSixStarSupply.Sphere G B)

local notation "R" => (B.toRotationSystem)

include sph

/-- The vertex opposite a dart lies at the preceding neighbour. -/
theorem corner_tip (d e : G.Dart) (h : B.vertexRotation e = d) :
    tip R d = e.snd := by
  have inv : (R).rho ((R).alpha ((R).phi ((R).phi d))) = d :=
    EulerianDartGeometry.triangular R (ofSimple B sph) d
  have eq := (R).rho.injective (inv.trans h.symm)
  exact congrArg (fun z : G.Dart => z.snd) eq

theorem corner_angle (d : G.Dart) :
    Corner B d.fst (tip R d) d.snd ∧ G.Adj d.snd (tip R d) := by
  let e := B.vertexRotation.symm d
  have eq : B.vertexRotation e = d := B.vertexRotation.apply_symm_apply d
  have ed : e.fst = d.fst := by rw [← eq]; exact (B.vertexRotation_fst e).symm
  constructor
  · rw [corner_tip B sph d e eq,← ed]
    exact ⟨e.adj,ed.symm ▸ d.adj,
      eq.trans (SimpleGraph.Dart.ext _ _ (Prod.ext ed.symm rfl))⟩
  have a := ((R).phi d).adj
  change G.Adj ((R).vertOf ((R).phi d)) ((R).vertOf ((R).alpha ((R).phi d))) at a
  rw [← target _ ((R).phi d),target R d] at a
  exact a

theorem corner_only (large : ∀ v, 3 ≤ G.degree v) {a b c : V}
    (h : Corner B a b c) (k : Corner B a c b) : False := by
  obtain ⟨ab,ac,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  let d : G.Dart := ⟨(a,b),ab⟩
  have h2 : ((R).rho ^ 2) d = d := by
    rw [pow_two,Equiv.Perm.mul_apply]
    exact (congrArg B.vertexRotation h).trans k
  have dv := ((EulerianDartGeometry.vertex_cycle R (ofSimple B sph) a).pow_apply_eq
    (by simp [RotationSystem.dartsAt,d,Data.toRotationSystem] :
      d ∈ (R).dartsAt a)).mp h2
  change degree R a ∣ 2 at dv
  rw [EulerianSimpleColouring.degree] at dv
  exact (by decide : ¬3 ≤ (2 : ℕ)) (le_trans (large a) (Nat.le_of_dvd (by decide) dv))

theorem dart_of_corner {a b c : V} (h : Corner B a b c) :
    ∃ d : G.Dart, d.fst = a ∧ d.snd = c ∧ tip R d = b := by
  obtain ⟨ab,ac,h⟩ := h
  exact ⟨⟨(a,c),ac⟩,rfl,rfl,corner_tip B sph _ ⟨(a,b),ab⟩ h⟩


end
end FourColor.EdgeTurn
