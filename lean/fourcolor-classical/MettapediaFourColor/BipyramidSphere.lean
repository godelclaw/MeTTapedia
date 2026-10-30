import MettapediaFourColor.BipyramidDarts
import Mettapedia.GraphTheory.FourColor.GoertzelV24PermutationOrbitSurgery

/-!
# The bipyramid formulas give a spherical triangulation

A single cyclic rim supplies connectedness and the cyclic pole rotations.
The six dart types split into triangular faces. Exact dart, edge and face
counts give Euler characteristic two for every rim length at least three.
-/

namespace FourColor.BipyramidDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24PermutationOrbitSurgery

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem sameCycle_intertwine {A B : Type*} [Fintype A] [Fintype B]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (f : A → B)
    (step : ∀ x, q (f x) = f (p x)) {x y : A} (cycle : p.SameCycle x y) :
    q.SameCycle (f x) (f y) := by
  obtain ⟨k,hk⟩ := exists_nat_pow_apply_eq cycle
  have power (k : ℕ) : (q ^ k) (f x) = f ((p ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ',mul_apply,ih,step]
  exact ⟨k,by simpa only [zpow_natCast,hk] using power k⟩

theorem rim_cycle (i : I) (d : Dart I) (atRim : source c d = .inl i) :
    (rho c).SameCycle (1,i) d := by
  rcases d with ⟨k,j⟩
  fin_cases k <;> simp only [source,Sum.inl.injEq,reduceCtorEq] at atRim
  · subst j
    exact SameCycle.refl _ _
  · subst j
    exact ⟨2,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩
  · subst j
    exact ⟨1,rfl⟩
  · subst i
    exact ⟨3,by norm_num [rho,turn,pow_succ,Equiv.Perm.mul_apply] <;> rfl⟩

theorem cyclic (rim : ∀ i j, c.SameCycle i j) :
    VertexRotationCyclic (system c root noFixed) := by
  intro a b same
  change source c a = source c b at same
  cases eq : source c a with
  | inl i =>
    exact (rim_cycle c i a eq).symm.trans (rim_cycle c i b (same.symm.trans eq))
  | inr pole =>
    rcases a with ⟨k,i⟩
    rcases b with ⟨l,j⟩
    fin_cases k <;> fin_cases l <;> simp [source] at eq same
    · exact sameCycle_intertwine c.symm (rho c) (fun i => (0,i))
        (fun _ => rfl) ((sameCycle_inv).mpr (rim i j))
    · exact sameCycle_intertwine c (rho c) (fun i => (2,i))
        (fun _ => rfl) (rim i j)

theorem connected : (rotationPrimalGraph (system c root noFixed)).Connected := by
  let R := system c root noFixed
  have spoke (i : I) (pole : Bool) :
      (rotationPrimalGraph R).Adj (.inr pole) (.inl i) := by
    cases pole
    · exact ⟨(0,i),rfl,rfl⟩
    · exact ⟨(2,i),rfl,rfl⟩
  have reaches (v : Vertex I) : (rotationPrimalGraph R).Reachable (.inr false) v := by
    rcases v with i | pole
    · exact (spoke i false).reachable
    · cases pole
      · exact .rfl
      · exact (spoke root false).reachable.trans (spoke root true).reachable.symm
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem triangles : ∀ f : OrbitFace (system c root noFixed),
    (orbitFaceDarts (system c root noFixed) f).card = 3 :=
  EulerianDartGeometry.triangles_of_cube (system c root noFixed) (face_cube c)

theorem geometry (rim : ∀ i j, c.SameCycle i j) :
    EulerianSphere.Geometry (system c root noFixed) := by
  let R := system c root noFixed
  refine ⟨connected c root noFixed,cyclic c root noFixed rim,?_,triangles c root noFixed⟩
  have darts : Fintype.card R.D = 6 * Fintype.card I := by
    change Fintype.card (Fin 6 × I) = _
    simp
  have edges := R.card_darts_eq_twice_card_edges
  rw [darts] at edges
  have faces := sum_card_orbitFaceDarts_eq_card_darts R
  have each : ∀ f : OrbitFace R, (orbitFaceDarts R f).card = 3 := triangles c root noFixed
  simp_rw [each] at faces
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,darts] at faces
  change (Fintype.card (I ⊕ Bool) : ℤ) - _ + _ = 2
  simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
  dsimp only [R] at edges faces
  omega

end
end FourColor.BipyramidDarts
