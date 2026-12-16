import Mettapedia.Combinatorics.WitnessRigidity.Monochrome

/-!
# Isolating the independent sets in one digit

With the switch on, all vertex factors are the same. A selected
edge multiplies the weight by a power of the equal-endpoint weight.
With the switch off, the extra paths guarantee the same divisibility.
Integer arithmetic therefore separates the desired messages.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {V E : Type*} [DecidableEq V] {k : ℕ}
variable [Fintype V] [Fintype E] (G : Edges V E)

def Edges.sets : Finset (Finset V) :=
  univ.filter fun x => ∀ e, ¬ (G.left e ∈ x ∧ G.right e ∈ x)

def Edges.selected : Finset (Finset (Option V)) := G.sets.image insertNone

theorem Edges.selected_card : G.selected.card = G.sets.card :=
  card_image_of_injective _ insertNone.injective

theorem Edges.mem_selected (z : Finset (Option V)) :
    z ∈ G.selected ↔ none ∈ z ∧ ∀ e, ¬ (some (G.left e) ∈ z ∧ some (G.right e) ∈ z) := by
  rw [selected,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨none_mem_insertNone,by simpa [sets] using hx⟩
  · rintro ⟨hz,h⟩
    exact ⟨eraseNone z,by simpa [sets] using h,by rw [insertNone_eraseNone,insert_eq_of_mem hz]⟩

theorem Edges.score_on (a b : ℕ) {z : Finset (Option V)} (hz : z ∈ G.selected) :
    G.score a b z = diff a b ^ (2*(Fintype.card E+1)) := by
  obtain ⟨hs,h⟩ := (G.mem_selected z).mp hz
  have he (e) : G.factor a b z e = diff a b ^ 2 := by
    have := h e
    unfold factor triple
    apply ite_eq_right
    by_cases hl : some (G.left e) ∈ z <;> by_cases hr : some (G.right e) ∈ z <;>
      simp_all [bit]
  rw [score,prod_eq_pow_card (fun i _ => he i),card_univ,mul_add,mul_one,pow_add,pow_mul]
  simp [path,unary,bit,hs,mul_comm]

theorem Edges.score_off (a b : ℕ) {z : Finset (Option V)} (hz : z ∉ G.selected) :
    same a b ^ 2 ∣ G.score a b z := by
  rw [G.mem_selected] at hz
  by_cases hs : none ∈ z
  · have hh := fun h => hz (And.intro hs h)
    change ¬ (∀ e, ¬ (some (G.left e) ∈ z ∧ some (G.right e) ∈ z)) at hh
    push Not at hh
    obtain ⟨e,hl,hr⟩ := hh
    have he : G.factor a b z e = same a b ^ 2 := by
      simp [factor,triple,bit,hs,hl,hr]
    rw [score,← he]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ e)) _
  · rw [score]
    apply dvd_mul_of_dvd_left
    simp [path,unary,bit,hs]

def multiplier (m e k a b : ℕ) :=
  b * (a*b)^m * (diff a b) ^ (2*(e+1)*k)

theorem Edges.isolate (k a b : ℕ) :
    G.summed k a b ≡ multiplier (Fintype.card V) (Fintype.card E) k a b * G.sets.card
      [MOD same a b ^ (2*k)] := by
  let f (z : Finset (Option V)) := directMass partner a b z * G.score a b z ^ k
  have he (z) (hz : z ∈ G.selected) :
      f z = multiplier (Fintype.card V) (Fintype.card E) k a b := by
    unfold f
    rw [direct_on a b z ((G.mem_selected z).mp hz).1,
      G.score_on a b hz,multiplier,pow_mul _ (2*(Fintype.card E+1))]
  have hh : same a b ^ (2*k) ∣ ∑ z ∈ univ \ G.selected, f z := by
    apply dvd_sum
    intro z hz
    rw [pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (G.score_off a b (mem_sdiff.mp hz).2) k) _
  change (∑ z, f z) ≡ _ [MOD _]
  rw [← sum_sdiff (subset_univ G.selected),sum_const_nat he,G.selected_card,mul_comm G.sets.card]
  exact ((Nat.modEq_zero_iff_dvd.mpr hh).add (Nat.ModEq.refl _)).trans (by rw [zero_add])

theorem Edges.readout [DecidableEq E] (k a b : ℕ) (hp : 0 < same a b) :
    (partition (G.words k) (uniform a b) / same a b ^ (Fintype.card E * k))
      ≡ multiplier (Fintype.card V) (Fintype.card E) k a b * G.sets.card
      [MOD same a b ^ (2*k)] := by
  rw [G.mass_eq,Nat.mul_div_cancel_left _ (pow_pos hp _)]
  exact G.isolate k a b

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
