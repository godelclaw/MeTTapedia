import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentSpectrum

/-!
# When short covers are absent only the leading coefficient can contribute
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
theorem leading (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (P : Polynomial ℝ) (hm : P.Monic) (hs : ∀ i < P.natDegree, ¬ Exposes p q f g t w i) :
    contrast p q f g (fun z => P.eval (amount w z)) =
      contrast p q f g (fun z => covers t w z (Fin P.natDegree)) := by
  rw [formula hp hq h ht,sum_range_succ,sum_eq_zero,zero_add,hm.coeff_natDegree,one_mul]
  intro i hi
  rw [← moment hp hq h ht]
  apply mul_eq_zero_of_right
  exact Classical.byContradiction fun hn => hs i (mem_range.mp hi) (exposed hp hq h ht hn)

theorem complement_mean {Z : Type*} (hp : Law p) (a : X → Z) (c : ℝ) (u : Z → ℝ) :
    mean p ((fun z => c * (1 - u z)) ∘ a) = c * (1 - mean p (u ∘ a)) := by
  change mean p (c • ((fun _ => (1 : ℝ)) - (u ∘ a))) = _
  rw [mean_scale,mean_sub,mean_const hp]

theorem complement (hp : Law p) (hq : Law q) {Z : Type*} (a : X → Z) (b : Y → Z)
    (c : ℝ) (u : Z → ℝ) :
    contrast p q a b (fun z => c * (1 - u z)) = -c * contrast p q a b u := by
  rw [contrast,complement_mean hp,complement_mean hq,contrast]
  ring

def nodes (s : Finset ℕ) : Polynomial ℝ := ∏ a ∈ s, (Polynomial.X - Polynomial.C (a : ℝ))

omit [Fintype I] [DecidableEq I] in
theorem roots (s : Finset ℕ) {z : ∀ i, A i} (hs : 0 < weak V z → weak V z ∈ s) :
    (nodes s).eval (amount (unit V) z) = (nodes s).eval 0 * (1 - accepted V z) := by
  rw [count]
  by_cases hv : 0 < weak V z
  · have hh := accepts V z |>.mp hv
    simp only [nodes,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      accepted,JointTest.bit,ite_eq_left hh,sub_self,mul_zero]
    exact prod_eq_zero (hs hv) (sub_self _)
  have he := Nat.eq_zero_of_not_pos hv
  rw [accepts] at hv
  simp [he,accepted,JointTest.bit,hv]

theorem first_cover (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (s : Finset ℕ)
    (hs : ∀ z, mass p f z ≠ mass q g z → 0 < weak V z → weak V z ∈ s)
    (hn : ∀ i < s.card, ¬ Exposes p q f g t (unit V) i) :
    contrast p q f g (fun z => covers t (unit V) z (Fin s.card)) =
      -(∏ a ∈ s, -(a : ℝ)) * contrast p q f g (accepted V) := by
  have hd : (nodes s).natDegree = s.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card s _
  have hm : (nodes s).Monic := Polynomial.monic_prod_X_sub_C _ _
  have hc := leading hp hq h ht _ hm (hd.symm ▸ hn)
  rw [hd] at hc
  rw [← hc,test_congr (fun z hz => roots s (hs z hz)),complement hp hq]
  simp [nodes,Polynomial.eval_prod]

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
