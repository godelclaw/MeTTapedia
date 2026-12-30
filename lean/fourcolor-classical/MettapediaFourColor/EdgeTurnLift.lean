import MettapediaFourColor.EdgeTurnPhase

/-!
# Gluing independent readings of vertex stars on the sphere
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

include geo

private theorem universal {A : Type} (p : R.D → A)
    (turn : ∀ d, p (R.rho d) = p d) (flip : ∀ d, p (R.alpha d) = p d)
    (x y : R.D) : p x = p y := by
  have h := wordReachable_pair_all_of_primalConnected R geo.connected geo.cyclic x y
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨g,member,rfl⟩ := step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih.trans (turn _).symm
    · exact ih.trans (flip _).symm

theorem corner_constant (p : V ⊕ OrbitFace R → F2) (zero : both R p = 0)
    (u v) : p u = p v := by
  have atD (d) : p (.inl (R.vertOf d)) = p (.inr (dartOrbitFace R d)) :=
    add_right_cancel ((congrFun zero d).trans (zmod2_add_self _).symm)
  let f (d : R.D) := p (.inl (R.vertOf d))
  have turn (d) : f (R.rho d) = f d := by simp [f,R.vert_rho]
  have flip (d) : f (R.alpha d) = f d := by
    refine (atD _).trans ?_
    rw [← across,← atD]
    exact turn d
  have eq (a : V ⊕ OrbitFace R) : p a = f R.outer := by
    rcases a with x|k
    · obtain ⟨d,rfl⟩ := vertex_surjective R geo x
      exact universal R geo f turn flip d _
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R k
    exact (atD d).symm.trans (universal R geo f turn flip d _)
  exact (eq u).trans (eq v).symm

theorem rim_constant (q : E → F2) (zero : rim R q = 0)
    (u v) : q u = q v := by
  let f (d : R.D) := q (R.edgeOf d)
  have turn (d) : f (R.rho d) = f d := by
    have eq : f (R.rho d) + f (R.rho.symm (R.rho d)) = 0 := congrFun zero (R.rho d)
    rw [Equiv.symm_apply_apply] at eq
    exact add_right_cancel (eq.trans (zmod2_add_self _).symm)
  have eq (a : E) : q a = f R.outer := by
    have two := R.edge_fiber_two a
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      (fun d => R.edgeOf d = a)).card)
    rw [← (Finset.mem_filter.mp hd).2]
    exact universal R geo f turn (by simp [f,R.edge_alpha]) d _
  exact (eq u).trans (eq v).symm

/-- Two local signs per edge only need to agree on their difference.
Then some choice of one flip per vertex aligns all three views of
each triangle. Euler's identity supplies the rank equality. -/
theorem lift {x : R.D → F2} (agree : Agrees R x) :
    ∃ (u : V → F2) (v : OrbitFace R → F2),
      ∀ d, x d = u (R.vertOf d) + v (dartOrbitFace R d) := by
  have size : Fintype.card R.D + 2 ≤ Fintype.card (V ⊕ OrbitFace R) + Fintype.card E := by
    rw [Fintype.card_sum]
    have e := geo.euler
    have d := R.card_darts_eq_twice_card_edges
    omega
  obtain ⟨p,hp⟩ := HexTurn.Net.realize (both R) (rim R)
    (corner_constant R geo) (rim_constant R geo)
    size
    (fun p => annihilate R (agree_both R p)) x (annihilate R agree)
  exact ⟨p ∘ Sum.inl,p ∘ Sum.inr,fun d => (congrFun hp d).symm⟩

end
end FourColor.EdgeTurn
