import Mettapedia.Combinatorics.WitnessRigidity.MassPlane
import Mettapedia.Combinatorics.WitnessRigidity.JetLayers

/-!
# Passing through an arbitrary two-dimensional ideal quotient
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset Module Peirce
open scoped Classical
open Jet

variable {V : Type*} [AddCommGroup V] [Module F V] {n k : ℕ}
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Traced (B : V →ₗ[F] V →ₗ[F] V) (K : Submodule F V) (n : ℕ) :=
  ∃ E : Point n →ₗ[F] V, Shared (Plane.read K B ∘ E)

def restriction (B : V →ₗ[F] V →ₗ[F] V)
    (U : Point k →ₗ[F] V) (R : (V ⧸ T) →ₗ[F] Point k) :
    Point k →ₗ[F] Point k →ₗ[F] Point k where
  toFun x := R.comp (T.mkQ.comp ((B (U x)).comp U))
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem Traced.plane [Fintype V] (v : Traced B K n)
    (a : T ≤ K) (s : Plane.Stable K B) (h : ∀ x y, B x y = B y x)
    (d : finrank F K = finrank F T + 2) : Traced B T (n+2) := by
  obtain ⟨E,v⟩ := v
  obtain ⟨U,R,u,r⟩ := section_maps a d
  obtain ⟨G,g⟩ := extend E U
  let H := restriction B U R
  let D := mixed B E U R
  refine ⟨G,v.plane _ (restrict a) (old a h s E U G u g) H D ?_
    (fun t w => congrArg (R ∘ T.mkQ) (h (U t) (U w)))⟩
  intro x t w e
  have b (i : P) :
      R (Plane.read T B (G (join x i))) =
        R (Plane.read T B (E x)) + family H D x i := by
    simp only [family,Plane.quad,Plane.read,value,g,D,mixed_apply,map_add,
      LinearMap.add_apply,LinearMap.id_apply,h (U i) (E x),r]
    change _ = _ + (_ + R (T.mkQ (B (U i) (U i))))
    abel
  have l := congrArg R e
  simp only [Function.comp_apply,b] at l
  exact add_left_cancel l

theorem Traced.one (v : Traced B K n)
    (a : T ≤ K) (s : Plane.Stable K B) (h : ∀ x y, B x y = B y x)
    (e : V) (i : e ∈ K) (p : B e e ∉ T) : Traced B T (n+1) := by
  obtain ⟨E,v⟩ := v
  let U := (LinearMap.toSpanSingleton F V e).comp (LinearMap.proj 0 : Point 1 →ₗ[F] F)
  obtain ⟨G,g⟩ := extend E U
  refine ⟨G,v.trit _ (restrict a) (old a h s E U G (fun t => K.smul_mem (t 0) i) g) ?_⟩
  intro x
  refine (changes (E x) e p).trans (card_le_card ?_)
  intro z l
  obtain ⟨t,_,rfl⟩ := mem_image.mp l
  exact mem_image.mpr ⟨![t],mem_univ _,congrArg (Plane.read T B) (g x ![t])⟩

theorem Traced.zero [Fintype V] (v : Traced B K n)
    (a : T ≤ K) (s : Plane.Stable K B) (h : ∀ x y, B x y = B y x)
    (d : finrank F K = finrank F T + k)
    (z : ∀ e ∈ K, B e e ∈ T) : Traced B T (n+k) := by
  obtain ⟨E,v⟩ := v
  obtain ⟨U,R,u,r⟩ := section_maps a d
  obtain ⟨G,g⟩ := extend E U
  refine ⟨G,v.normal _ (restrict a) (old a h s E U G u g) (mixed B E U R) ?_⟩
  intro x t y e
  have b (i : Point k) :
      R (Plane.read T B (G (join x i))) =
        R (Plane.read T B (E x)) + (i + mixed B E U R x i) := by
    have q : T.mkQ (B (U i) (U i)) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr (z _ (u _))
    simp only [Plane.read,value,g,mixed_apply,map_add, LinearMap.add_apply,
      h (U i) (E x),q,map_zero,r]
    abel
  have l := congrArg R e
  simp only [Function.comp_apply,b] at l
  exact add_left_cancel l

end Mettapedia.Combinatorics.WitnessRigidity.Mass
