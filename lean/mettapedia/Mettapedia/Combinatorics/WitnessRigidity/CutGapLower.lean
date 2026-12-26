import Mettapedia.Combinatorics.WitnessRigidity.CutGapBlocks

/-!
# A lower bound from independent outputs of an ordered product
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable {E : Type*} [Fintype E] {n a b c h : ℕ}

omit [Fintype E] in
theorem append_inj {x x' : Word E a} {y y' : Word E b}
    (e : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun e (Fin.castAdd b i)
  · funext i
    simpa only [Fin.append_right] using congrFun e (Fin.natAdd a i)

theorem cut_test {π : R →ₗ[K] K} {τ : R →ₗ[K] A} (test : Cubic π τ)
    {f : Word E n → R} (ind : LinearIndependent K (τ ∘ f))
    (ok : Realizes f w) (e : a+(b+c) = n) :
    Fintype.card E ^ a ≤ w ∨ Fintype.card E ^ b ≤ w*w ∨ Fintype.card E ^ c ≤ w := by
  subst n
  let join (t : Word E a × Word E b × Word E c) :=
    Fin.append t.1 (Fin.append t.2.1 t.2.2)
  have inj : Function.Injective join := by
    rintro ⟨u,v,z⟩ ⟨u',v',z'⟩ e
    obtain ⟨rfl,e⟩ := append_inj (x := u) (x' := u') e
    obtain ⟨rfl,rfl⟩ := append_inj (x := v) (x' := v') e
    rfl
  obtain ⟨M,i,j,eq⟩ := ok
  let L : Layers E R a w := fun p => M (Fin.castAdd (b+c) p)
  let N : Layers E R (b+c) w := fun p => M (Fin.natAdd a p)
  let B : Layers E R b w := fun p => N (Fin.castAdd c p)
  let T : Layers E R c w := fun p => N (Fin.natAdd b p)
  have t := triple test (f := fun u v z => f (Fin.append u (Fin.append v z)))
    (ind.comp join inj) (run L) (run B) (run T) i j (by
      intro u v z
      rw [eq,run_append]
      change (run L u * run N (Fin.append v z)) i j = _
      rw [run_append])
  simpa only [Word,Fintype.card_fun,Fintype.card_fin] using t

theorem lower {π : R →ₗ[K] K} {τ : R →ₗ[K] A} (test : Cubic π τ)
    {f : Word E n → R} (ind : LinearIndependent K (τ ∘ f))
    (ok : Realizes f w) (len : 4*h = n) : Fintype.card E ^ h ≤ w := by
  have t := cut_test test ind ok (show h+(h+h+h) = n by omega)
  rcases t with le|le|le
  · exact le
  · rw [pow_add] at le
    exact le_of_not_gt fun lt => le.not_gt (Nat.mul_self_lt_mul_self lt)
  · exact le

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
