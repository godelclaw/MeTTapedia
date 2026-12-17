import Mettapedia.Combinatorics.WitnessRigidity.ProbeException

/-!
# Coefficient bands for arbitrary budgets above twice minimum

Read every full layer forced at the preceding power of two,
then a part of one further layer. Charge its entries according to
the number of new pivot sites needed to reach them.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

def reached (m k b B : ℕ) :=
  Affordable m k b B ∧ (k = 1 → b = m → 3 ≤ m → 3 * 2^m ≤ B)

instance (m k b B : ℕ) : Decidable (reached m k b B) := by
  unfold reached Affordable
  infer_instance

def band (D : Finset ι) (k B : ℕ) : Finset (Finset ι) :=
  layers D D.card k ∪
    univ.filter (fun T => T.card+(k+1) = D.card ∧ reached Dᶜ.card k (T \ D).card B)

theorem leading_pivot (h : DegreeLE f D.card) (e : coefficient f D ≠ 0) :
    Pivot (twist f) Dᶜ := by
  have v : DegreeLE f Dᶜᶜ.card := by rwa [compl_compl]
  have z : coefficient f Dᶜᶜ ≠ 0 := by rwa [compl_compl]
  rw [coefficient_eq] at z
  exact ⟨v.on_complement,right_ne_zero_of_mul z⟩

theorem band_fixes (ceil : B < 2^(Dᶜ.card+k+1)) : Fixes D B (band D k B) := by
  intro f g hd hd' ne eq w z read
  have p := leading_pivot hd ne
  have q := leading_pivot hd' (by rwa [← eq])
  have ord := full_rows hd hd' eq (k := k) (fun T h => read T (mem_union_left _ h))
  suffices twist f = twist g by
    funext x
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun this x)
  by_contra n
  rw [← weight_twist] at w z
  obtain ⟨T,sz,d,c,e⟩ := first_change p q ord n (by omega) ceil
  have room : reached Dᶜ.card k (Dᶜ \ T).card B := by
    refine ⟨c,?_⟩
    rintro rfl same big
    by_contra low
    rw [same] at e
    exact n (e.below_three p q big (by omega) (by omega))
  have a : Tᶜ.card+(k+1) = D.card := by
    have := card_le_univ T
    have := card_le_univ D
    rw [card_compl] at sz ⊢
    omega
  have b : Tᶜ \ D = Dᶜ \ T := by ext; simp [and_comm]
  have h := read Tᶜ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,by rwa [b]⟩))
  rw [coefficient_eq,coefficient_eq] at h
  exact d (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
