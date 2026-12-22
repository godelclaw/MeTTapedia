import Mettapedia.Combinatorics.WitnessRigidity.JetAffine

/-!
# Concatenating two linear parametrizations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset Module
open scoped Classical

variable {n k : ℕ}

theorem plus (x y : Point n) (t u : Point k) :
    join (x+y) (t+u) = join x t + join y u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [join,join,join]
    have l : Fin.tail (t+u) = (Fin.tail t + Fin.tail u : Point k) := rfl
    rw [l,ih]
    ext i
    cases i using Fin.cases <;> simp

theorem times (c : F) (x : Point n) (t : Point k) :
    join (c • x) (c • t) = c • join x t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [join,join]
    have l : Fin.tail (c • t) = (c • Fin.tail t : Point k) := rfl
    rw [l,ih]
    ext i
    cases i using Fin.cases <;> simp

theorem onto (u : Point (n+k)) : ∃ (x : Point n) (t : Point k), join x t = u := by
  induction k with
  | zero => exact ⟨u,0,rfl⟩
  | succ k ih =>
    obtain ⟨x,t,h⟩ := ih (Fin.tail u)
    exact ⟨x,Fin.cons (u 0) t,by rw [join_cons,h,Fin.cons_self_tail]⟩

def stack (n k : ℕ) : (Point n × Point k) ≃ₗ[F] Point (n+k) := by
  let f : Point n × Point k →ₗ[F] Point (n+k) := {
    toFun := fun p => join p.1 p.2
    map_add' := fun p q => plus _ _ _ _
    map_smul' := fun c p => times _ _ _ }
  have eq : Fintype.card (Point n × Point k) = Fintype.card (Point (n+k)) := by
    simp [Point,pow_add]
  apply LinearEquiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card f).mpr
  refine ⟨?_, eq⟩
  intro u
  obtain ⟨x,t,e⟩ := onto u
  exact ⟨(x,t),e⟩

theorem extend {V : Type*} [AddCommGroup V] [Module F V]
    (E : Point n →ₗ[F] V) (U : Point k →ₗ[F] V) :
    ∃ G : Point (n+k) →ₗ[F] V, ∀ x t, G (join x t) = E x + U t := by
  refine ⟨(E.coprod U).comp (stack n k).symm.toLinearMap,fun x t => ?_⟩
  change E.coprod U ((stack n k).symm (stack n k (x,t))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.Jet
