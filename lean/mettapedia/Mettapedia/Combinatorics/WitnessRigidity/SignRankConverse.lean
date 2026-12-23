import Mettapedia.Combinatorics.WitnessRigidity.SignRankSpace

/-!
# The product forms have minimum derivative rank
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

theorem local_zero : ∀ (b : Bool) (t : F), (b = true → t ≠ 0) →
    ∀ z : Letter, z.1+z.2 ≠ 0 →
    symbol b t (z+(1,-1)) = symbol b t (z+ -(1,-1)) ∨
    symbol b t (z+z) = symbol b t (z+ -z) := by
  decide +kernel

theorem directional {T : Code S →ₗ[F] Y}
    (r : ∀ x, eval d L B x = d + T (encode S s x)) (c : Word I) (i : I) (z : Letter)
    (e : symbol (decide (i ∈ S)) (s i) (c i+z) =
      symbol (decide (i ∈ S)) (s i) (c i+ -z)) :
    jacobian L B c (Pi.single i z) = 0 := by
  let v : Word I := Pi.single i z
  have t : encode S s (c+v) = encode S s (c+ -v) := by
    apply ext_code
    intro j
    rw [read_encode,read_encode]
    by_cases h : j = i
    · simpa only [h,Pi.add_apply,Pi.neg_apply,v,Pi.single_eq_same] using e
    simp [v,h]
  have g : eval d L B (c+v) = eval d L B (c+ -v) := by rw [r,r,t]
  rw [Ternary.expand,Ternary.expand,map_neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg] at g
  change jacobian L B c v = 0
  linear_combination (norm := abel) third (jacobian L B c v) - g

theorem rank_of_quiet [Fintype I] (q : Ternary.quiet L B) (c : Word I) (t : signs c) :
    finrank F (jacobian L B c).range ≤ Fintype.card I := by
  let J := jacobian L B c
  let w := fun i => radial J c i + Ternary.vertical J i
  let U := Submodule.span F (Set.range w)
  have incl : J.range ≤ U := by
    rintro _ ⟨x,rfl⟩
    have e (i : I) : ∃ a b : F, x i = a • c i + b • ((1,-1) : Letter) :=
      (by decide : ∀ z y : Letter, z.1+z.2 ≠ 0 →
        ∃ a b : F, y = a • z + b • ((1,-1) : Letter)) _ _ (t i)
    choose a b f using e
    have m : x = move c a b := funext f
    rw [m,move_sum]
    apply U.sum_mem
    intro i _
    have n : radial J c i + Ternary.vertical J i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    have k : Ternary.vertical J i = 0 ∨ radial J c i = 0 := q c t i
    rcases k with h|h
    · rw [h,add_zero] at n
      simpa only [h,smul_zero,add_zero] using U.smul_mem (a i) n
    rw [h,zero_add] at n
    simpa only [h,smul_zero,zero_add] using U.smul_mem (b i) n
  let _ : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range w)
  exact (Submodule.finrank_mono incl).trans (finrank_range_le_card w)

theorem converse [Fintype I] {T : Code S →ₗ[F] Y} (h : ∀ i ∈ S, s i ≠ 0)
    (inj : Function.Injective T) (r : ∀ x, eval d L B x = d + T (encode S s x)) :
    Test d L B := by
  constructor
  · intro x a y b e
    rw [r,r] at e
    exact (faithful h T).mpr inj x a y b (add_left_cancel e)
  apply rank_of_quiet
  intro c g i
  rcases local_zero (decide (i ∈ S)) (s i) (fun u => h i (of_decide_eq_true u)) (c i) (g i)
    with t|t
  · exact .inl (directional r c i (1,-1) t)
  exact .inr (directional r c i (c i) t)

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
