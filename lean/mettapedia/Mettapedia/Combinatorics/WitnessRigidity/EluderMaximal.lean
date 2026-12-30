import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateTree
import Mettapedia.Combinatorics.WitnessRigidity.EluderRank

/-!
# Pooling paths with comparable families of distinguishable pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable {H : (Q → Bool) → Prop} {V : Finset Q} {z : Q → Bool}

variable {O : Type*} [DecidableEq Q] {t : QueryTree Q Bool O d}
variable {E : Finset (Q → Bool)}


def Incomparable (H : (Q → Bool) → Prop) (t : QueryTree Q Bool O d)
    (E : Finset (Q → Bool)) :=
  ∀ x ∈ E, ∀ y ∈ E, Below H (t.trace x) (t.trace y) → x = y

def Dominates (H : (Q → Bool) → Prop) (t : QueryTree Q Bool O d)
    (U E : Finset (Q → Bool)) :=
  ∀ x ∈ U, ∃ y ∈ E, Below H (t.trace x) (t.trace y)

theorem maximal (H : (Q → Bool) → Prop) (t : QueryTree Q Bool O d)
    (U : Finset (Q → Bool)) :
    ∃ E ⊆ U, Incomparable H t E ∧
      ∀ x ∈ U, ∃ y ∈ E, Below H (t.trace x) (t.trace y) := by
  let L := U.powerset.filter (Dominates H t U)
  have he : U ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    fun x hx => ⟨x,hx,Below.mono Subset.rfl⟩⟩
  obtain ⟨E,hE,hm⟩ := exists_min_image L Finset.card ⟨U,he⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hE
  have hs := mem_powerset.mp hs
  refine ⟨E,hs,?_,hc⟩
  intro x hx y hy hb
  by_contra hn
  apply (card_erase_lt_of_mem hx).not_ge (hm _ ?_)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),?_⟩
  intro u hu
  obtain ⟨z,hz,hb'⟩ := hc u hu
  by_cases he : z = x
  · subst z
    exact ⟨y,mem_erase.mpr ⟨Ne.symm hn,hy⟩,hb'.trans hb⟩
  exact ⟨z,mem_erase.mpr ⟨he,hz⟩,hb'⟩

theorem Incomparable.apart (h : Incomparable H t E) : Apart t E := by
  intro x hx y hy he
  exact h x hx y hy (Below.mono (LocalCertificate.trace_eq t he).subset)

/-- If two paths split at the last genuine branching query on one of
them, both read all its branching coordinates. Incomparability supplies
a disagreement missed by all those coordinates. -/
theorem Incomparable.save (h : Incomparable H t E)
    (hp : ∀ u ∈ E, ∀ v ∈ E, H (mask u v)) (hx : x ∈ E) :
    forks t E x ≤ rank H (t.trace x) - 1 := by
  by_cases hn : 0 < forks t E x
  · obtain ⟨S,hs,he,hc⟩ := common_sequence t hx (P := fun y => y ∈ E) (fun _ hy => hy)
    obtain ⟨y,hy,hne,ht⟩ := hc hn
    have hh := advance he (hp x hx) hs
      (fun h' => hne (h x hx y hy (h'.trans (Below.mono ht))).symm)
    omega
  omega

theorem Incomparable.kraft (h : Incomparable H t E)
    (hp : ∀ u ∈ E, ∀ v ∈ E, H (mask u v)) :
    ∑ x ∈ E, weight (rank H (t.trace x) - 1) ≤ 1 :=
  h.apart.priced _ fun _ hx => h.save hp hx

theorem Incomparable.bound (h : Incomparable H t E)
    (hp : ∀ u ∈ E, ∀ v ∈ E, H (mask u v))
    (hr : ∀ x ∈ E, rank H (t.trace x) ≤ n) :
    E.card ≤ 2^(n-1) := by
  have he : (E.card : ℚ) * weight (n-1) ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact h.apart.priced _ (fun x hx => (h.save hp hx).trans (Nat.sub_le_sub_right (hr x hx) 1))
  rw [weight,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at he
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
