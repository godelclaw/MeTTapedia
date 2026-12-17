import Mettapedia.Combinatorics.WitnessRigidity.AccessMembership

/-!
# The cost of observing every response of a polynomial decoder

The two parts of the code are the stored public bits and a shared
advice string. The coefficient of an advice monomial T has public
degree at most d − |T|. Terms of pure advice are free to observe
when comparing the responses of two public stores.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {X J H K : Type*} [Field K] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] {d e : ℕ}

def Expansion (g : Finset (J ⊕ H) → K) (d : ℕ) :=
  ∃ u : Finset H → Finset J → K, (∀ T, DegreeLE (u T) (d-#T)) ∧
    ∀ z h, g (z.disjSum h) = ∑ T, u T z * monomial K T h

theorem expansion_law : LinearLaw (fun g : Finset (J ⊕ H) → K => Expansion g d) := by
  constructor
  · exact ⟨fun _ _ => 0,fun _ => power_id.mp (constant 0),by simp⟩
  · rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    refine ⟨fun T z => u T z + v T z,fun T => power_id.mp (Submodule.add_mem _
      (power_id.mpr (hu T)) (power_id.mpr (hv T))),?_⟩
    intro z h
    simp only [eu,ev,add_mul,sum_add_distrib]
  rintro c a ⟨u,hu,eu⟩
  refine ⟨fun T z => c * u T z,fun T =>
    power_id.mp (Submodule.smul_mem _ c (power_id.mpr (hu T))),?_⟩
  intro z h
  simp only [eu,mul_sum,mul_assoc]

theorem expand {g : Finset (J ⊕ H) → K} (deg : DegreeLE g d) : Expansion g d := by
  apply deg.test id expansion_law
  intro S hs
  refine ⟨fun T => if T = S.toRight then monomial K S.toLeft else 0,?_,?_⟩
  · intro T
    dsimp only
    split
    · subst T
      have h : #S.toLeft + #S.toRight = #S := card_toLeft_add_card_toRight
      exact ((monomial_cost K _).mono (by omega)).degree
    exact power_id.mp (Submodule.zero_mem _)
  intro z h
  rw [sum_eq_single_of_mem S.toRight (mem_univ _)]
  · by_cases m : S.toLeft ⊆ z <;> simp [monomial,subset_disjSum,m]
  intro T _ ne
  simp [ne]

def charge (H : Type*) [Fintype H] [DecidableEq H] (d : ℕ) :=
  ∑ T : Finset H, (d-#T)

theorem charge_two (H : Type*) [Fintype H] [DecidableEq H] :
    charge H 2 = 2 + Fintype.card H := by
  have split (T : Finset H) : 2-#T =
      (if T = ∅ then 2 else 0) + ∑ i : H, if T = {i} then 1 else 0 := by
    rcases Nat.eq_zero_or_pos #T with h|h
    · simp [card_eq_zero.mp h]
    by_cases one : #T = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      simp
    rw [sum_eq_zero]
    · simp [(card_pos.mp h).ne_empty,show 2-#T = 0 by omega]
    exact fun i _ => ite_eq_right (fun hi => one (card_eq_one.mpr ⟨_,hi⟩))
  simp_rw [charge,split,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Finset H))) (t := (univ : Finset H))]
  simp

theorem polynomial_chart {V : Set (X → F)} {c : X → Finset J}
    {g : Finset (J ⊕ H) → F} (deg : DegreeLE g d) (cheap : EncodesAt V c e) :
    Local V (charge H d * (e+e)) (fun x h => g ((c x).disjSum h)) := by
  obtain ⟨u,hu,eu⟩ := expand deg
  unfold charge
  rw [sum_mul]
  refine Local.family univ (fun T x => u T (c x)) _ (fun T _ => ?_) ?_
  · rw [mul_add]
    apply Local.ternary
    apply pullback c _ (power_id.mpr (hu T))
    rintro _ ⟨j,rfl⟩
    exact cheap j
  intro x y he
  funext h
  rw [eu,eu]
  exact sum_congr rfl fun T _ => congrArg (· * monomial F T h) (he T (mem_univ T))

end Mettapedia.Combinatorics.WitnessRigidity.Access
