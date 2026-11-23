import MettapediaFourColor.NativeThreeStar
import MettapediaFourColor.NativeTriangularMinimum
import MettapediaFourColor.TriangularFaceVertices

/-!
# Low seam degrees force a nested parallel contact

At a two-valent endpoint the two incident triangles share a third vertex.
Their other edges are distinct in a sphere with more than three vertices.
The parallel edges force the other endpoint to have degree at least four.
All statements keep actual dart identities.
-/
namespace FourColor.NativeSmallSeamGeometry

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

theorem edge_distinct {a b : R.D} (source : R.vertOf a = R.vertOf b) (distinct : a ≠ b) :
    R.edgeOf a ≠ R.edgeOf b := by
  intro same
  rcases R.edge_fiber_two_cases rfl same with equal | reverse
  · exact distinct equal
  · rw [reverse] at source
    exact R.no_self_loops b source.symm

include geometry

theorem four_of_parallel (a b : R.D) (source : R.vertOf a = R.vertOf b)
    (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b)) (distinct : a ≠ b) :
    4 ≤ degree R (R.vertOf a) := by
  have lower := NativeTriangularMinimum.minimum_two R geometry (R.vertOf a)
  by_contra! small
  rcases (show degree R (R.vertOf a) = 2 ∨ degree R (R.vertOf a) = 3 by omega) with two | three
  · have atB : b ∈ R.dartsAt (R.vertOf a) := by simp [RotationSystem.dartsAt,source]
    rw [two_star R geometry a two,Finset.mem_insert,Finset.mem_singleton] at atB
    rcases atB with equal | equal
    · exact distinct equal.symm
    · rw [equal] at target
      exact two_rim_distinct_vertices R geometry a two target
  · obtain ⟨i,atB⟩ := NativeThreeStar.hub_dart R a geometry three b source.symm
    have equal : NativeThreeStar.neighbour R a 0 = NativeThreeStar.neighbour R a i := by
      simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,← atB,
        NativeThreeStar.spoke,Fin.val_zero,pow_zero,Perm.one_apply] using target
    have atZero := NativeThreeStar.neighbour_injective R a geometry three equal
    subst i
    exact distinct atB

variable (d : R.D)
local notation "u" => R.vertOf d
local notation "v" => R.vertOf (R.alpha d)

theorem large_of_interior (interior : ∀ w, w ≠ u → w ≠ v → 3 ≤ degree R w) :
    3 < Fintype.card V := by
  by_contra! small
  have card : Fintype.card V = 3 := by
    have lower := TriangularFaceVertices.vertex_count R geometry
    omega
  let w := R.vertOf (R.phi (R.phi d))
  have notU : w ≠ u := TriangularFaceVertices.source_two_ne R geometry d
  have notV : w ≠ v := fun eq => TriangularFaceVertices.source_step_ne R (R.phi d)
    (eq.trans (R.vert_phi_eq_vert_alpha d).symm)
  have high := interior w notU notV
  let remaining := (Finset.univ : Finset V).erase w
  have two : remaining.card = 2 := by
    simp only [remaining,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,card]
  have estimate := Finset.sum_le_sum (s := remaining)
    (fun x _ => show (6 : ℤ) - (degree R x : ℤ) ≤ 4 by
      have lower := NativeTriangularMinimum.minimum_two R geometry x
      omega)
  have balance := EulerianSphere.curvature R geometry
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w)] at balance
  change (∑ x ∈ remaining, ((6 : ℤ) - (degree R x : ℤ))) + (6 - (degree R w : ℤ)) =
    12 at balance
  rw [Finset.sum_const,two] at estimate
  change (∑ x ∈ remaining, ((6 : ℤ) - (degree R x : ℤ))) ≤ 8 at estimate
  omega

private theorem from_two (two : degree R u = 2) (large : 3 < Fintype.card V) :
    ∃ e f : R.D, R.vertOf e = v ∧ R.vertOf f = v ∧
      R.vertOf (R.alpha e) = R.vertOf (R.alpha f) ∧
      R.vertOf (R.alpha e) ≠ u ∧ R.vertOf (R.alpha e) ≠ v ∧ R.edgeOf e ≠ R.edgeOf f := by
  let e := R.rho (R.alpha d)
  let f := R.alpha (R.rho (R.alpha (R.rho d)))
  obtain ⟨first,second⟩ := two_triangle_links R geometry d two
  have atE : R.vertOf e = v := R.vert_rho _
  have atF : R.vertOf f = v := (R.vert_rho f).symm.trans (congrArg R.vertOf second)
  have targetE : R.vertOf (R.alpha e) = R.vertOf (R.alpha (R.rho d)) :=
    (R.vert_rho (R.alpha e)).symm.trans (congrArg R.vertOf first)
  have targetF : R.vertOf (R.alpha f) = R.vertOf (R.alpha (R.rho d)) := by
    change R.vertOf (R.alpha (R.alpha (R.rho (R.alpha (R.rho d))))) = _
    rw [R.alpha_involutive,R.vert_rho]
  refine ⟨e,f,atE,atF,targetE.trans targetF.symm,?_,?_,?_⟩
  · rw [targetE,← R.vert_rho d]
    exact (R.no_self_loops (R.rho d)).symm
  · rw [targetE]
    exact (two_rim_distinct_vertices R geometry d two).symm
  · exact edge_distinct R (atE.trans atF.symm) (nonbase_rim_distinct R geometry d two large)

theorem other_four (two : degree R u = 2) (large : 3 < Fintype.card V) :
    4 ≤ degree R v := by
  obtain ⟨e,f,atE,atF,same,_,_,distinct⟩ := from_two R geometry d two large
  rw [← atE]
  exact four_of_parallel R geometry e f (atE.trans atF.symm) same
    (fun h => distinct (congrArg R.edgeOf h))

/-- An actual adjacent seam whose interior has minimum degree three costs six. -/
theorem degree_sum {a b : V} (edge : (rotationPrimalGraph R).Adj a b)
    (interior : ∀ w, w ≠ a → w ≠ b → 3 ≤ degree R w) :
    6 ≤ degree R a + degree R b := by
  obtain ⟨d,first,last⟩ := edge
  have large := large_of_interior R geometry d (by simpa only [first,last] using interior)
  by_cases two : degree R a = 2
  · have bound := other_four R geometry d (first.symm ▸ two) large
    rw [last] at bound
    omega
  by_cases two' : degree R b = 2
  · have bound := other_four R geometry (R.alpha d) (last.symm ▸ two') large
    rw [R.alpha_involutive,first] at bound
    omega
  have lowA := NativeTriangularMinimum.minimum_two R geometry a
  have lowB := NativeTriangularMinimum.minimum_two R geometry b
  omega

end
end FourColor.NativeSmallSeamGeometry
