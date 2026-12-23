import Mettapedia.Combinatorics.WitnessRigidity.DisplacementPartition

/-!
# Equal polar forms and equivalent restricted partitions, unequal prediction costs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset
variable {K : Type*} [Field K]

theorem horizontal (two : (2 : K) ≠ 0) {v x : Space K}
    (h : ¬ ∀ y, interaction v y = 0) (i : interaction v x = 0) :
    x.1 = 0 := by
  have t : 2 * v.1 * x.1 = 0 := congrArg (fun a => a.2.2) i
  by_contra n
  have e : v.1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right n)).resolve_left two
  have a : v.2.1*x.1 + x.2.1*v.1 = 0 := congrArg Prod.fst i
  rw [e,mul_zero,add_zero] at a
  have j := (mul_eq_zero.mp a).resolve_right n
  exact h (fun y => by simp [interaction,e,j])

theorem matched (two : (2 : K) ≠ 0) (v : Space K × K) :
    Equivalent (augmented interaction) (reveal K bent) (reveal K straight) v := by
  by_cases a : (∀ x, interaction v.1 x = 0) ∧ v.2 = 0
  · exact reveal_equivalent shear twice read v a.1 a.2
  have z (r : v.2 = 0) (x : Space K) (i : interaction v.1 x = 0) : x.1 = 0 :=
    horizontal two (fun p => a ⟨p,r⟩) i
  refine ⟨id,fun _ => rfl,fun _ => Iff.rfl,fun x y i j => ?_⟩
  have c (r : v.2 = 0) (u w : Space K) (k : interaction v.1 u = 0)
      (l : interaction v.1 w = 0) : (bent u = bent w ↔ u = w) ∧
        (straight u = straight w ↔ u = w) := by
    exact ⟨by simp [bent,Prod.ext_iff,z r u k,z r w l],
      by simp [straight,Prod.ext_iff,z r u k,z r w l]⟩
  constructor
  · intro e
    have q := reveal_injective (f := bent) i j
      (fun r u w k l => (c r u w k l).1.mp) e
    exact congrArg _ q
  intro e
  have q := reveal_injective (f := straight) i j
    (fun r u w k l => (c r u w k l).2.mp) e
  exact congrArg _ q

theorem repeated (two : (2 : K) ≠ 0) (n : ℕ) (v : Fin n → Space K × K) :
    Equivalent (fun x y j => augmented interaction (x j) (y j))
      (copies n (reveal K bent)) (copies n (reveal K straight)) v :=
  repeat_equivalent (matched two) n v

theorem shared_polar :
    Polar (reveal K (bent (K := K))) (augmented interaction) ∧
    Polar (reveal K (straight (K := K))) (augmented interaction) :=
  ⟨augmented_polar bent_polar,augmented_polar straight_polar⟩

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
