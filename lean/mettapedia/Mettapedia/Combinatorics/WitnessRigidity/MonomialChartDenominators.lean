import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartSupport

/-!
# Clearing denominators in a polynomial change of coordinates

It suffices to lift each variable up to a nonzero monomial. Every
finite collection of target polynomials then has a common denominator
of the same form.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r : ℕ} {σ τ K R I : Type*}

variable [Field K] {f : Poly σ K →+* Poly τ K}

def Lifts (f : Poly σ K →+* Poly τ K) (p : Poly τ K) :=
  ∃ (d q : Poly σ K), Single (f d) ∧ f q = f d * p

structure Chart (f : Poly σ K →+* Poly τ K) : Prop where
  inj : Function.Injective f
  constants : ∀ c, f (C c) = C c
  lift_X : ∀ i, Lifts f (X i)

variable {p q : Poly τ K}

theorem Lifts.mul (hp : Lifts f p) (hq : Lifts f q) : Lifts f (p*q) := by
  obtain ⟨a,u,ha,eu⟩ := hp
  obtain ⟨b,v,hb,ev⟩ := hq
  refine ⟨a*b,u*v,by rw [map_mul]; exact ha.mul hb,?_⟩
  rw [map_mul,map_mul,eu,ev]
  ac_rfl

theorem Lifts.add (hp : Lifts f p) (hq : Lifts f q) : Lifts f (p+q) := by
  obtain ⟨a,u,ha,eu⟩ := hp
  obtain ⟨b,v,hb,ev⟩ := hq
  refine ⟨a*b,b*u+a*v,by rw [map_mul]; exact ha.mul hb,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,eu,ev,mul_add]
  rw [← mul_assoc, ← mul_assoc, mul_comm (f b) (f a)]

theorem Chart.clear (h : Chart f) (p : Poly τ K) : Lifts f p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨1,C c,by rw [map_one]; exact .one, by rw [map_one,one_mul,h.constants]⟩
  | add _ _ u v => exact u.add v
  | mul_X _ i u => exact u.mul (h.lift_X i)

theorem Chart.common (h : Chart f) [Fintype I] (p : I → Poly τ K) :
    ∃ (d : Poly σ K) (q : I → Poly σ K), Single (f d) ∧ ∀ i, f (q i) = f d * p i := by
  choose a u ha eu using fun i => h.clear (p i)
  let d := ∏ i, a i
  choose b eb using fun i => (Finset.dvd_prod_of_mem a (mem_univ i) : a i ∣ d)
  refine ⟨d,fun i => b i * u i,?_,fun i => ?_⟩
  · unfold d
    rw [map_prod]
    exact .prod fun i _ => ha i
  · dsimp only [d]
    rw [eb i,map_mul,map_mul,eu,mul_left_comm,mul_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
