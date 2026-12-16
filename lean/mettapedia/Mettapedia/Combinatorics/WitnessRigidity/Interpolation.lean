import Mettapedia.Combinatorics.WitnessRigidity.Locality

/-!
# Interpolation from two small batches of coefficients

Let Y be the complement of a known nonzero degree-d monomial. Under
the small support promise, reading the pivot and its md single exchanges
selects at most d−1 further top coefficients. Those readings and d
neighbouring degree-(d−1) coefficients determine the entire polynomial
function. A ternary Boolean indicator may replace the lower layer by
one known satisfying assignment.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}
variable {a b : ι} {r : Option (ι × Finset ι)}

/-- Coefficient of the squarefree monomial supported on T. -/
def coefficient (f : Finset ι → K) (T : Finset ι) : K :=
  (-1:K)^T.card * ∑ x ∈ T.powerset, (-1:K)^x.card * f x

def topSamples (Y : Finset ι) (r : Option (ι × Finset ι)) : Finset (Finset ι) :=
  neighbourhood Y ∪ extraLayer Y r

def samples (Y : Finset ι) (r : Option (ι × Finset ι)) : Finset (Finset ι) :=
  topSamples Y r ∪ nextLayer Y

omit [DecidableEq K] in
theorem Selects.top_bound (hr : Selects f Y r) (hd : Yᶜ.card = d) :
    (topSamples Y r).card ≤ 1 + Y.card * d + (d - 1) := by
  rw [← hd]
  exact (card_union_le ..).trans (Nat.add_le_add (neighbourhood_bound _) hr.extra_bound)

omit [DecidableEq K] in
theorem Selects.sample_bound (hr : Selects f Y r) (hd : Yᶜ.card = d) :
    (samples Y r).card ≤ 1 + Y.card * d + (d - 1) + d :=
  (card_union_le ..).trans (Nat.add_le_add (hr.top_bound hd) ((nextLayer_bound Y).trans hd.le))

omit [DecidableEq K] in
theorem Selects.top_degree (hr : Selects f Y r) (hs : S ∈ topSamples Y r) :
    Sᶜ.card = Yᶜ.card := by
  rcases mem_union.mp hs with h|h
  · rw [card_compl,card_compl,neighbourhood_size h]
  · rw [card_compl,card_compl,hr.extra_size h]

omit [DecidableEq K] in
theorem Selects.sample_degree (hr : Selects f Y r) (hs : S ∈ samples Y r) :
    Sᶜ.card = Yᶜ.card ∨ Sᶜ.card + 1 = Yᶜ.card := by
  rcases mem_union.mp hs with h|h
  · exact Or.inl (hr.top_degree h)
  · right
    have := card_le_univ S
    rw [card_compl,card_compl]
    rw [nextLayer_size h] at *
    omega

omit [DecidableEq K] in
theorem coefficient_eq (f : Finset ι → K) (S : Finset ι) :
    coefficient f Sᶜ = (-1:K)^Sᶜ.card * face (twist f) S ∅ := by
  rw [face_empty]
  rfl

omit [DecidableEq K] in
theorem agree_of_coefficients {L : Finset (Finset ι)}
    (h : ∀ T ∈ L, coefficient f Tᶜ = coefficient g Tᶜ) : AgreeOn (twist f) (twist g) L := by
  intro S hs
  have he := h S hs
  rw [coefficient_eq,coefficient_eq] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

omit [DecidableEq K] in
theorem DegreeLE.on_complement (hd : DegreeLE f Yᶜ.card) :
    Vanishes (twist f) Y.card := by
  have he : Fintype.card ι - Yᶜ.card = Y.card := by
    rw [card_compl]
    have := card_le_univ Y
    omega
  rwa [← he, ← degree_iff]

theorem DegreeLE.small (hd : DegreeLE f Yᶜ.card) (h : 2 * weight f < 3 * 2^Y.card)
    (hp : coefficient f Yᶜ ≠ 0) : SmallPivot (twist f) Y := by
  rw [coefficient_eq] at hp
  exact ⟨⟨hd.on_complement,right_ne_zero_of_mul hp⟩,by rwa [weight_twist]⟩

theorem DegreeLE.interpolate (hd : DegreeLE f Yᶜ.card) (h : 2 * weight f < 3 * 2^Y.card)
    (hp : coefficient f Yᶜ ≠ 0) (hr : Selects (twist f) Y r)
    (hd' : DegreeLE g Yᶜ.card) (h' : 2 * weight g < 3 * 2^Y.card)
    (he : ∀ T ∈ samples Y r, coefficient f Tᶜ = coefficient g Tᶜ) : f = g := by
  have hc := agree_of_coefficients he
  have hf : twist f = twist g := hr.determines (hd.small h hp) hd'.on_complement
    (by rwa [weight_twist]) (fun _ ht => hc _ (mem_union_left _ (mem_union_left _ ht)))
    (fun _ ht => hc _ (mem_union_left _ (mem_union_right _ ht)))
    (fun _ ht => hc _ (mem_union_right _ ht))
  funext x
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun hf x)

theorem Indicator.interpolate {f g : Finset ι → F} (hf : Indicator f) (hg : Indicator g)
    (hd : DegreeLE f Yᶜ.card) (h : 2 * weight f < 3 * 2^Y.card)
    (hp : coefficient f Yᶜ ≠ 0) (hr : Selects (twist f) Y r)
    (hd' : DegreeLE g Yᶜ.card) (h' : 2 * weight g < 3 * 2^Y.card)
    (he : ∀ T ∈ topSamples Y r, coefficient f Tᶜ = coefficient g Tᶜ)
    (hz : f z ≠ 0) (hz' : g z ≠ 0) : f = g := by
  have hc := agree_of_coefficients he
  exact hr.determines_seed (hd.small h hp) hd'.on_complement
    (by rwa [weight_twist]) (fun _ ht => hc _ (mem_union_left _ ht))
    (fun _ ht => hc _ (mem_union_right _ ht)) hf hg hz hz'

end Mettapedia.Combinatorics.WitnessRigidity
