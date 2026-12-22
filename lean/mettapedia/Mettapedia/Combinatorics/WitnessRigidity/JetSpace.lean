import Mettapedia.Combinatorics.WitnessRigidity.JetPencil
import Mettapedia.Combinatorics.WitnessRigidity.JetScalar
import Mettapedia.Combinatorics.WitnessRigidity.PlaneLayers

/-!
# Choosing coordinates for an ideal quotient
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module F V] {n k : ℕ}
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def restrict (a : T ≤ K) : (V ⧸ T) →ₗ[F] V ⧸ K :=
  T.mapQ K LinearMap.id (show T ≤ K.comap LinearMap.id from fun _ j => a j)

theorem old (a : T ≤ K) (h : ∀ x y, B x y = B y x) (s : Plane.Stable K B)
    (E : Point n →ₗ[F] V) (U : Point k →ₗ[F] V)
    (G : Point (n+k) →ₗ[F] V) (u : ∀ t, U t ∈ K) (g : ∀ x t, G (join x t) = E x + U t)
    (x : Point n) (t : Point k) :
    restrict a (Plane.read T B (G (join x t))) = Plane.read K B (E x) := by
  rw [g]
  exact s.blind h _ _ (u _)

def mixed (B : V →ₗ[F] V →ₗ[F] V) (E : Point n →ₗ[F] V) (U : Point k →ₗ[F] V)
    (R : (V ⧸ T) →ₗ[F] Point k) : Point n →ₗ[F] Point k →ₗ[F] Point k where
  toFun x := 2 • (R.comp (T.mkQ.comp ((B (E x)).comp U)))
  map_add' x y := by
    ext z
    simp [map_add,two_smul]
    abel
  map_smul' c x := by
    ext z
    simp [map_smul,two_smul]

theorem mixed_apply (B : V →ₗ[F] V →ₗ[F] V) (E : Point n →ₗ[F] V)
    (U : Point k →ₗ[F] V) (R : (V ⧸ T) →ₗ[F] Point k) (x : Point n) (t : Point k) :
    mixed B E U R x t = R (T.mkQ (B (E x) (U t))) + R (T.mkQ (B (E x) (U t))) := by
  simp [mixed,two_smul]

variable [Fintype V]

theorem section_maps (a : T ≤ K) (r : finrank F K = finrank F T + k) :
    ∃ (U : Point k →ₗ[F] V) (R : (V ⧸ T) →ₗ[F] Point k),
      (∀ t, U t ∈ K) ∧ ∀ t, R (T.mkQ (U t)) = t := by
  obtain ⟨S,j,d,v⟩ := Flag.section_space K T
  rw [Flag.visible, inf_eq_right.mpr a,r,Nat.add_sub_cancel_left] at v
  let e := LinearEquiv.ofFinrankEq (R := F) (Point k) S (by simp [Point,v])
  let U := S.subtype.comp e.toLinearMap
  have p : (T.mkQ.comp U).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr (fun x b => ?_)
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    exact Submodule.disjoint_def.mp d _ (e x).property ((Submodule.Quotient.mk_eq_zero T).mp b)
  obtain ⟨R,b⟩ := (T.mkQ.comp U).exists_leftInverse_of_injective p
  exact ⟨U,R,fun x => j (e x).property,fun x => LinearMap.congr_fun b x⟩

end Mettapedia.Combinatorics.WitnessRigidity.Jet
