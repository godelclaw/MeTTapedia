import MettapediaFourColor.EulerianDartDeletion

/-!
# The six darts removed at a degree-two star

The two incident triangles supply a literal triangular set of three
edges. Removing those six darts deletes the hub and one of the two rim
edges. In a non-base map the other rim edge survives.
-/

namespace FourColor.EulerianTwoStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def removed : Finset R.D :=
  {d,R.alpha d,R.rho d,R.alpha (R.rho d),R.rho (R.alpha d),R.alpha (R.rho (R.alpha d))}

def keep (x : R.D) : Prop := x ∉ removed R d

theorem removed_closed (x : R.D) (h : x ∈ removed R d) :
    R.alpha x ∈ removed R d := by
  simp only [removed,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [R.alpha_involutive]

theorem keep_closed (x : R.D) (h : keep R d x) : keep R d (R.alpha x) := by
  intro missing
  exact h (by simpa only [R.alpha_involutive] using removed_closed R d _ missing)

variable (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
include geometry two

theorem outer_edge_target : R.vertOf (R.alpha (R.rho (R.alpha d))) =
    R.vertOf (R.alpha (R.rho d)) := by
  rw [← R.vert_rho (R.alpha (R.rho (R.alpha d))),
    (two_triangle_links R geometry d two).1]

private theorem pair_sources :
    R.vertOf d ≠ R.vertOf (R.alpha d) ∧
    R.vertOf d ≠ R.vertOf (R.alpha (R.rho d)) ∧
    R.vertOf (R.alpha d) ≠ R.vertOf (R.alpha (R.rho d)) := by
  refine ⟨R.no_self_loops d,?_,two_rim_distinct_vertices R geometry d two⟩
  simpa only [R.vert_rho] using R.no_self_loops (R.rho d)

/-- Each removed dart has one of the six different ordered endpoint pairs
of the actual local triangle. Thus all six darts are distinct. -/
theorem removed_card : (removed R d).card = 6 := by
  let chart : Fin 6 → R.D :=
    ![d,R.alpha d,R.rho d,R.alpha (R.rho d),R.rho (R.alpha d),R.alpha (R.rho (R.alpha d))]
  have h0 := (pair_sources R d geometry two).1
  have h1 := (pair_sources R d geometry two).2.1
  have h2 := (pair_sources R d geometry two).2.2
  have target := outer_edge_target R d geometry two
  have injective : Function.Injective chart := by
    intro i j same
    have src := congrArg R.vertOf same
    have dst := congrArg (fun x => R.vertOf (R.alpha x)) same
    fin_cases i <;> fin_cases j
    all_goals first | rfl | skip
    all_goals dsimp [chart] at src dst
    all_goals try simp only [R.alpha_involutive,R.vert_rho,target] at src dst
    all_goals tauto
  have image : Finset.univ.image chart = removed R d := by
    ext x
    simp [chart,removed,Fin.exists_fin_succ,eq_comm]
  rw [← image,Finset.card_image_of_injective _ injective]
  simp

theorem removed_hub_fibre : (R.dartsAt (R.vertOf d)) ⊆ removed R d := by
  rw [two_star R geometry d two]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [removed]

theorem keep_not_hub (x : R.D) (h : keep R d x) : R.vertOf x ≠ R.vertOf d := by
  intro same
  apply h
  apply removed_hub_fibre R d geometry two
  simpa [RotationSystem.dartsAt] using same

theorem other_rim_kept (nonbase : 3 < Fintype.card V) :
    keep R d (R.rho (R.alpha (R.rho d))) := by
  have distinct := nonbase_rim_distinct R geometry d two nonbase
  have sources := pair_sources R d geometry two
  have link := (two_triangle_links R geometry d two).2
  intro member
  simp only [removed,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with eq | eq | eq | eq | eq | eq
  · exact sources.2.1 (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · exact sources.2.2 (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · exact sources.2.1 (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · have same := congrArg (fun x => R.rho (R.alpha x)) eq
    rw [link,R.alpha_involutive,two_period R geometry d two] at same
    exact sources.1 (congrArg R.vertOf same.symm)
  · exact sources.2.2 (by simpa only [R.vert_rho] using (congrArg R.vertOf eq).symm)
  · exact distinct (by simpa only [R.alpha_involutive] using (congrArg R.alpha eq).symm)

def outer (nonbase : 3 < Fintype.card V) : EulerianDartDeletion.Dart R (keep R d) :=
  ⟨R.rho (R.alpha (R.rho d)),other_rim_kept R d geometry two nonbase⟩

def reduced (nonbase : 3 < Fintype.card V) :=
  EulerianDartDeletion.rotation R (keep R d) (keep_closed R d)
    (outer R d geometry two nonbase)

theorem strict_darts (nonbase : 3 < Fintype.card V) :
    Fintype.card (reduced R d geometry two nonbase).D < Fintype.card R.D := by
  apply EulerianDartDeletion.strict_darts (removed := d)
  simp [keep,removed]

end
end FourColor.EulerianTwoStar
