import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsRelations
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsPrimitive
import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartBound

/-!
# A primitive presentation for the whole family of maximal minors

One scalar and one choice of constant rows work simultaneously for
all column lists, with or without repetitions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

open MonomialChart

variable {τ : Type*} [Field K] {A B : Table r J (Poly σ K)}
  {f : Poly σ K →+* Poly τ K}

theorem chart_constants (h : Chart f) :
    constants (A.map f) = constants A := by
  ext v
  have eq : f ∘ C ∘ v = (C ∘ v : J → Poly τ K) := funext (fun _ => h.constants _)
  change Member (A.map f) (C ∘ v) ↔ Member A (C ∘ v)
  rw [← eq,member_map h.inj]

theorem chart_large (h : Chart f) : Large (A.map f) ↔ Large A := by
  unfold Large
  exact exists_congr fun j => by rw [← map_minors, ← map_zero f,h.inj.ne_iff]

variable [Fintype J]

theorem presentation (ha : Large A) (dirs : Directions A) :
    ∃ (s : Finset (Fin r)), ∃ B g, Frame A s B ∧ Closed A s B ∧ count A = s.card ∧
      Primitive (minors B) ∧ Content (minors A) g ∧
      ∀ j, minors A j = g * minors B j := by
  obtain ⟨s,T,h,sat⟩ := ha.close
  have prim := sat.primitive ha h dirs
  obtain ⟨d,eq⟩ := prim.multiple (q := minors A) h.full fun i j => by
    rw [mul_comm,mul_comm (minors A j)]
    exact h.sub.cross ha h.full j i
  have gp : Content (minors A) d := by
    refine ⟨fun i => ⟨_,eq i⟩,fun g div => prim.cancel ?_⟩
    exact fun i => (eq i) ▸ div i
  exact ⟨s,T,d,h,sat,sat.count ha h,prim,gp,eq⟩

theorem reduced (h : Chart f) (ha : Large (A.map f)) (hb : Large B) (sub : Within B A)
    (prim : Primitive (minors B)) {p : (Fin r → J) → Poly τ K} {g : Poly τ K}
    (gp : Content (minors (A.map f)) g) (e : ∀ i, minors (A.map f) i = g * p i) :
    ∃ d : Poly τ K, Single d ∧ ∀ j, f (minors B j) = d * p j := by
  obtain ⟨j,hj⟩ := ha
  have cross := sub.cross ((chart_large h).mp ⟨j,hj⟩) hb
  have out := gp.quotient ⟨j,hj⟩ e
  rw [e] at hj
  obtain ⟨d,hd⟩ := out.multiple (q := f ∘ minors B) ⟨j,right_ne_zero_of_mul hj⟩
    (fun u v => by
      have eq := congrArg f (cross u v)
      rw [map_mul,map_mul,map_minors f A,map_minors f A,e,e,mul_left_comm,
        mul_left_comm (f (minors B v))] at eq
      exact mul_left_cancel₀ (left_ne_zero_of_mul hj) eq)
  exact ⟨d,h.divisor prim (fun i => ⟨p i,hd i⟩),hd⟩

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
