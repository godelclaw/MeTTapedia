import Mettapedia.Combinatorics.WitnessRigidity.ChordRadical
import Mettapedia.Combinatorics.WitnessRigidity.ChordConfined

/-!
# Annihilating all quadratic tests after projecting onto the outputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace
variable {I : Type*} [Fintype I] [DecidableEq I] {i j : I}

theorem expand_right (Q : Quad (Word I) F) (x y : Word I) :
    Q x y = ∑ k, y k * Q x (basis k) := by
  simpa only [map_sum,map_smul,smul_eq_mul,basis] using
    (congrArg (Q x) (coordinates_sum y)).symm

theorem twice_sum (Q : Quad (Word I) F) (x : Word I) :
    Q x x + Q x x = ∑ k, ∑ l, mix Q (basis k) (basis l) * (x k * x l) := by
  have g := expand_left (Q + Q.flip) x
  rw [show Q x x + Q x x = (Q + Q.flip) x x from rfl,g]
  apply sum_congr rfl
  intro k _
  rw [expand_right,mul_sum]
  exact sum_congr rfl fun l _ => by
    change x k * (x l * mix Q (basis k) (basis l)) = _
    ring

variable {a : F} {Q : Quad (Word I) F}

theorem Null.silent (h : Null a Q) (m : ∀ i j, mix Q (e i) (v j) = 0)
    (R : Quad (Word I) F) :
    avg (fun x => (a + Q x x) * (R x x)^2) = 0 := by
  rw [h.constant]
  simp only [zero_add]
  let g (k l : I ⊕ I) (x : Word I) := mix Q (basis k) (basis l) *
      (x k * x l * (R x x)^2)
  have z (k l : I ⊕ I) : avg (g k l) = 0 := by
    unfold g
    rw [avg_mul]
    rcases k with i|i <;> rcases l with j|j
    · by_cases n : j = i
      · subst j
        change mix Q (e i) (e i) * _ = 0
        rw [mix,h.tt i,zero_add,zero_mul]
      rw [tt_square n,mul_zero]
    · exact (congrArg (fun c => c * _) (m i j)).trans (zero_mul _)
    · rw [mix,add_comm]
      exact (congrArg (fun c => c * _) (m j i)).trans (zero_mul _)
    exact (congrArg (fun c => c * _) (h.yy i j)).trans (zero_mul _)
  have t : avg (fun x => (Q x x + Q x x) * (R x x)^2) = 0 := by
    have e : (fun x => (Q x x + Q x x) * (R x x)^2) =
        (fun x => ∑ k, ∑ l, g k l x) := by
      funext x
      simp only [twice_sum,sum_mul,g,mul_assoc]
    rw [e,avg_sum _ (fun k x => ∑ l, g k l x)]
    exact sum_eq_zero fun k _ => (avg_sum _ (g k)).trans (sum_eq_zero fun l _ => z k l)
  simp only [avg,add_mul,mul_add,sum_add_distrib] at t
  exact Cross.Ternary.no_two t

variable {J : Type*}

def reading (Q : Quad (Word I) (Vec J)) (μ : Vec J →ₗ[F] F) : Quad (Word I) F where
  toFun x := μ.comp (Q x)
  map_add' x y := by ext z; simp
  map_smul' t x := by ext z; simp

variable [Fintype J] [DecidableEq J] {B : Quad (Word I) (Vec J)} {μ : Vec J →ₗ[F] F}

theorem projection (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value 0 0 B)) (n : j ≠ i) :
    ∃ a μ, Project B (fun x => x (.inl i) * x (.inr j)) a μ ∧ Null a (reading B μ) := by
  have degree := Trace.mul grid (coordinate (Sum.inl i : I ⊕ I)) (coordinate (.inr j))
  obtain ⟨b,w,r⟩ := conditional (f := fun x => x (.inl i) * x (.inr j)) small s degree
  refine ⟨b,w,r,fun f hf => ?_⟩
  obtain ⟨a,u,g⟩ := conditional small s hf
  refine (g (fun y => b + w y)).trans ?_
  have h := r (fun y => a + u y)
  exact (congrArg avg (funext fun x => mul_comm (a + u (B x x)) (b + w (B x x)))).trans
    (h.symm.trans (orthogonal n a (reading B u)))

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
