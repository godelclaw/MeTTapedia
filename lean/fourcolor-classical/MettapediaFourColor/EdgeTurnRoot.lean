import MettapediaFourColor.EdgeTurnRead

/-!
# The first triangle fixes all remaining colours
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

open GoertzelV24FaceDualConnectedness

variable {b : R.D → F2} {C T : (rotationPrimalGraph R).Coloring Color}

def AgreesAt (P Q : V → Color) (d : R.D) : Prop :=
  P (R.vertOf d) = Q (R.vertOf d) ∧
  P (R.vertOf (R.alpha d)) = Q (R.vertOf (R.alpha d)) ∧ P (tip R d) = Q (tip R d)

include geo

theorem proper3 (P : (rotationPrimalGraph R).Coloring Color) (d : R.D) :
    P (R.vertOf d) ≠ P (R.vertOf (R.alpha d)) ∧
    P (R.vertOf d) ≠ P (tip R d) ∧ P (R.vertOf (R.alpha d)) ≠ P (tip R d) := by
  have ne (e : R.D) : P (R.vertOf e) ≠ P (R.vertOf (R.phi e)) := by
    rw [target]
    exact P.valid ⟨e,rfl,rfl⟩
  have t := ne (R.phi (R.phi d))
  rw [EulerianDartGeometry.triangular R geo] at t
  rw [← target]
  exact ⟨ne d,t.symm,ne (R.phi d)⟩

omit geo in
private theorem choose_fourth (a b c d e : Color) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (ae : a ≠ e) (be : b ≠ e)
    (same : c = d ↔ c = e) : d = e := by
  by_cases cd : c = d
  · exact cd.symm.trans (same.mp cd)
  have ce := mt same.mpr cd
  by_contra de
  have too : ({a,b,c,d,e} : Finset Color).card ≤ Fintype.card Color := card_le_univ _
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,show Fintype.card Color = 4 by decide] at too

theorem across_edge {d : R.D} (p : Displays R C b) (q : Displays R T b)
    (atD : AgreesAt R C T d) : AgreesAt R C T (R.alpha d) := by
  obtain ⟨a,e,t⟩ := atD
  obtain ⟨ab,ac,bc⟩ := proper3 R geo C d
  obtain ⟨_,bd,ad⟩ := proper3 R geo C (R.alpha d)
  obtain ⟨_,be,ae⟩ := proper3 R geo T (R.alpha d)
  rw [R.alpha_involutive] at ad ae
  rw [← a] at ae
  rw [← e] at be
  refine ⟨e,by rwa [R.alpha_involutive],choose_fourth _ _ _ _ _ ab ac bc ad bd ae be ?_⟩
  exact (p d).symm.trans ((q d).trans (by rw [t]))

theorem along {d : R.D} (h : AgreesAt R C T d) : AgreesAt R C T (R.phi d) := by
  simp only [AgreesAt,tip,← target,EulerianDartGeometry.triangular R geo] at h ⊢
  exact ⟨h.2.1,h.2.2,h.1⟩

/-- The extra datum needed for labelled reconstruction is exactly
the colours of the three vertices of one triangle. -/
theorem determines {d : R.D} (p : Displays R C b) (q : Displays R T b)
    (initial : AgreesAt R C T d) : C = T := by
  have all (e : R.D) : AgreesAt R C T e := by
    have reach := wordReachable_pair_all_of_primalConnected R geo.connected geo.cyclic d e
    induction reach with
    | refl => exact initial
    | tail _ step ih =>
      obtain ⟨g,member,rfl⟩ := step
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      have flip := across_edge R geo p q ih
      rcases member with rfl|rfl
      · simpa only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive] using
          along R geo flip
      exact flip
  ext v
  obtain ⟨e,rfl⟩ := vertex_surjective R geo v
  exact (all e).1

end
end FourColor.EdgeTurn
