import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerPerm

/-!
# Support sizes along an affine line

Suppose one sample lies strictly between two others. Both endpoint
permutations agree with the corresponding middle permutation on every
moved input of the middle pair. Relative permutations therefore extend
the middle permutation by disjoint cycles. They cannot add one input.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Finset

variable {A J : Type*} [DecidableEq A] [Fintype A] [Fintype J] {p q : J → Perm A}

theorem extends_gap {u v : Perm A} (ext : ∀ a ∈ u.support, v a = u a) :
    #u.support = #v.support ∨ #u.support + 2 ≤ #v.support := by
  by_cases e : u = v
  · exact .inl (by rw [e])
  right
  have sub : u.support ⊆ v.support := fun a ha =>
    mem_support.mpr (by rw [ext a ha]; exact mem_support.mp ha)
  have diff : (u⁻¹ * v).support ⊆ v.support \ u.support := by
    intro a ha
    have ne : v a ≠ u a := by
      simpa only [mem_support, mul_apply, ne_eq, Perm.inv_eq_iff_eq] using ha
    have out : a ∉ u.support := fun h => ne (ext a h)
    have fixed : u a = a := by simpa [mem_support] using out
    exact mem_sdiff.mpr ⟨mem_support.mpr (by rwa [fixed] at ne),out⟩
  have le := card_le_card diff
  rw [card_sdiff_of_subset sub] at le
  have many := two_le_card_support_of_ne_one
    (f := u⁻¹ * v) (fun h => e (by simpa using (inv_mul_eq_iff_eq_mul.mp h).symm))
  omega

theorem shared_gap {i j : J} (pos : j ∈ sharing (score p q) i)
    (neg : j ∈ sharing (score q p) i) :
    #((p i)⁻¹ * q i).support = #((p j)⁻¹ * q j).support ∨
    #((p i)⁻¹ * q i).support + 2 ≤ #((p j)⁻¹ * q j).support := by
  apply extends_gap
  intro a ha
  have rev : a ∈ ((q i)⁻¹ * p i).support := by
    rw [← support_inv]
    simpa using ha
  have hm := shared_image pos (apply_mem_support.mpr ha)
  rw [mul_apply, Perm.inv_eq_iff_eq, hm, mul_apply,
    shared_image neg rev]
  simp

/-- Parameters on a line are shared by all observations. -/
def Parametrizes (p q : J → Perm A) (t : J → ℚ) : Prop :=
  ∃ (b d : A × A → ℚ), ∀ i x, score p q i x = b x + t i * d x

variable {t : J → ℚ} {i j k : J}

omit [Fintype A] [Fintype J] in
theorem Parametrizes.flip (h : Parametrizes p q t) : Parametrizes q p t := by
  obtain ⟨b,d,eq⟩ := h
  refine ⟨-b,-d, fun i x => ?_⟩
  have e := eq i x
  simp only [Pi.neg_apply, score] at e ⊢
  rw [mul_neg, ← neg_add, ← e, neg_sub]

omit [Fintype A] in
theorem Parametrizes.same (h : Parametrizes p q t) (e : t i = t j) :
    j ∈ sharing (score p q) i := by
  obtain ⟨b,d,eq⟩ := h
  exact sharing_iff.mpr fun x hix => by rwa [eq, ← e, ← eq]

omit [Fintype A] in
theorem Parametrizes.middle (h : Parametrizes p q t) (ij : t i < t j) (jk : t j < t k)
    (r : J) : r ∈ sharing (score p q) j := by
  obtain ⟨b,d,eq⟩ := h
  exact sharing_iff.mpr fun _ hj => middle_tight eq (score_le p q) ij jk hj r

def distance (a b : Perm A) : ℕ := #((a⁻¹ * b).support)

theorem Parametrizes.straddle (h : Parametrizes p q t) (ij : t i < t j)
    (bigI : 3 ≤ distance (p i) (q i)) (bigJ : 3 ≤ distance (p j) (q j))
    (small : distance (p k) (q k) = 2) : t i < t k ∧ t k < t j := by
  unfold distance at *
  have mid {u : J} (hu : 3 ≤ #((p u)⁻¹ * q u).support)
      (pos : k ∈ sharing (score p q) u) (neg : k ∈ sharing (score q p) u) : False := by
    have := shared_gap pos neg
    omega
  constructor
  · by_contra! ki
    rcases ki.eq_or_lt with e | lt
    · exact mid bigI (h.same e.symm) (h.flip.same e.symm)
    · exact mid bigI (h.middle lt ij k) (h.flip.middle lt ij k)
  · by_contra! jk
    rcases jk.eq_or_lt with e | lt
    · exact mid bigJ (h.same e) (h.flip.same e)
    · exact mid bigJ (h.middle ij lt k) (h.flip.middle ij lt k)

theorem Parametrizes.unique_of_three (h : Parametrizes p q t)
    (three : distance (p i) (q i) = 3) (bigJ : 3 ≤ distance (p j) (q j))
    (two : distance (p k) (q k) = 2) : t i = t j := by
  suffices ne : ¬ (t i < t k ∧ t k < t j) ∧ ¬ (t j < t k ∧ t k < t i) by
    rcases lt_trichotomy (t i) (t j) with lt | e | gt
    · exact False.elim (ne.1 (h.straddle lt three.ge bigJ two))
    · exact e
    · exact False.elim (ne.2 (h.straddle gt bigJ three.ge two))
  constructor <;> rintro ⟨l,r⟩ <;>
    have hgap := shared_gap (h.middle l r i) (h.flip.middle l r i) <;>
    unfold distance at three two <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
