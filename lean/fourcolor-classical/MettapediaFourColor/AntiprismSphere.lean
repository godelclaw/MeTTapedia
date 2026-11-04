import MettapediaFourColor.AntiprismDarts
import MettapediaFourColor.BipyramidSphere

/-!
# Spherical geometry of capped antiprisms

The two rings and poles have single cyclic rotations. Four triangular
faces per column give Euler characteristic two for every cyclic rim.
-/

namespace FourColor.AntiprismDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem top_cycle (i : I) (d : Dart I) (atRim : source c d = .inl (false,i)) :
    (rho c).SameCycle (1,i) d := by
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp only [source,Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq,
    true_and,false_and] at atRim
  all_goals subst_vars
  · exact SameCycle.refl _ _
  · exact ⟨1,rfl⟩
  · exact ⟨4,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩

theorem bottom_cycle (i : I) (d : Dart I) (atRim : source c d = .inl (true,i)) :
    (rho c).SameCycle (3,i) d := by
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp only [source,Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq,
    true_and,false_and] at atRim
  all_goals subst_vars
  · exact SameCycle.refl _ _
  · exact ⟨4,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩
  · exact ⟨1,by simp [rho,turn]⟩
  · exact ⟨2,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩
  · exact ⟨3,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩

theorem cyclic (rim : ∀ i j, c.SameCycle i j) :
    VertexRotationCyclic (system c root noFixed) := by
  intro a b same
  change source c a = source c b at same
  cases eq : source c a with
  | inl v =>
    rcases v with ⟨side,i⟩
    cases side
    · exact (top_cycle c i a eq).symm.trans (top_cycle c i b (same.symm.trans eq))
    · exact (bottom_cycle c i a eq).symm.trans (bottom_cycle c i b (same.symm.trans eq))
  | inr pole =>
    rcases a with ⟨k,i⟩
    rcases b with ⟨l,j⟩
    fin_cases k <;> fin_cases l <;> simp [source] at eq same
    · exact BipyramidDarts.sameCycle_intertwine c.symm (rho c) (fun i => (0,i))
        (fun _ => rfl) ((sameCycle_inv).mpr (rim i j))
    · exact BipyramidDarts.sameCycle_intertwine c (rho c) (fun i => (2,i))
        (fun _ => rfl) (rim i j)

theorem connected : (rotationPrimalGraph (system c root noFixed)).Connected := by
  let R := system c root noFixed
  have spoke (i : I) (pole : Bool) :
      (rotationPrimalGraph R).Adj (.inr pole) (.inl (pole,i)) := by
    cases pole
    · exact ⟨(0,i),rfl,rfl⟩
    · exact ⟨(2,i),rfl,rfl⟩
  have belt (i : I) : (rotationPrimalGraph R).Adj (.inl (false,i)) (.inl (true,i)) :=
    ⟨(8,i),rfl,rfl⟩
  have reaches (v : Vertex I) : (rotationPrimalGraph R).Reachable (.inr false) v := by
    rcases v with ⟨side,i⟩ | pole
    · cases side
      · exact (spoke i false).reachable
      · exact (spoke i false).reachable.trans (belt i).reachable
    · cases pole
      · exact .rfl
      · exact ((spoke root false).reachable.trans (belt root).reachable).trans
          (spoke root true).reachable.symm
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem triangles : ∀ f : OrbitFace (system c root noFixed),
    (orbitFaceDarts (system c root noFixed) f).card = 3 :=
  EulerianDartGeometry.triangles_of_cube (system c root noFixed) (face_cube c)

theorem geometry (rim : ∀ i j, c.SameCycle i j) :
    EulerianSphere.Geometry (system c root noFixed) := by
  let R := system c root noFixed
  refine ⟨connected c root noFixed,cyclic c root noFixed rim,?_,triangles c root noFixed⟩
  have darts : Fintype.card R.D = 12 * Fintype.card I := by
    change Fintype.card (Fin 12 × I) = _
    simp
  have edges := R.card_darts_eq_twice_card_edges
  rw [darts] at edges
  have faces := sum_card_orbitFaceDarts_eq_card_darts R
  have each : ∀ f : OrbitFace R, (orbitFaceDarts R f).card = 3 := triangles c root noFixed
  simp_rw [each] at faces
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,darts] at faces
  change (Fintype.card ((Bool × I) ⊕ Bool) : ℤ) - _ + _ = 2
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [R] at edges faces
  omega

end
end FourColor.AntiprismDarts
