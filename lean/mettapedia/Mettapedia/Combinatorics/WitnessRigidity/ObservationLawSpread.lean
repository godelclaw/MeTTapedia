import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawMask
import Mettapedia.Combinatorics.WitnessRigidity.JointTestSupport

/-!
# A discrepant transcript forces every pattern after one erasure
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {z : ∀ i, A i}

theorem spread (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (z : ∀ i, A i) {s : Finset I} {i : I} (hi : i ∉ s) :
    |mass p f z - mass q g z| ≤ mass p (fun x => (mask z (f x)).erase i) s := by
  have he : |imbalance p q f g z s| = |mass p f z - mass q g z| := by
    simp [alternating hp hq h,abs_mul,abs_pow]
  rw [← he]
  refine le_trans ?_ (split_mass p (mask z ∘ f) hi).symm.le
  have hn := flip hp hq h z hi
  unfold imbalance at hn ⊢
  have p₁ := mass_nn hp.nn (mask z ∘ f) s
  have p₂ := mass_nn hp.nn (mask z ∘ f) (insert i s)
  have q₁ := mass_nn hq.nn (mask z ∘ g) s
  have q₂ := mass_nn hq.nn (mask z ∘ g) (insert i s)
  rw [abs_le]
  constructor <;> linarith

theorem attained_of_pos {T : Type*} {a : X → T} {t : T}
    (ht : 0 < mass p a t) : ∃ x : Live p, a x.val = t := by
  by_contra! h
  apply ht.not_ge
  apply sum_nonpos
  intro x _
  by_cases hx : 0 < p x
  · have hn : a x ≠ t := h ⟨x,hx⟩
    simp [hn]
  split <;> simp [le_of_not_gt hx]

theorem many (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (i : I) (hne : mass p f z ≠ mass q g z) :
    2 ^ (Fintype.card I - 1) ≤ Fintype.card (Live p) := by
  let v (x : Live p) := (mask z (f x.val)).erase i
  have hs : (univ.erase i).powerset ⊆ univ.image v := by
    intro s hmem
    have hi : i ∉ s := fun he => notMem_erase i univ ((mem_powerset.mp hmem) he)
    obtain ⟨x,hx⟩ := attained_of_pos
      ((abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (spread hp hq h z hi))
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  have hc := (card_le_card hs).trans card_image_le
  simpa [card_erase_of_mem] using hc

theorem support_lower [Nonempty I] (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hne : ¬ Equal p q f g) :
    2 ^ (Fintype.card I - 1) ≤ min (Fintype.card (Live p)) (Fintype.card (Live q)) := by
  obtain ⟨z,hz⟩ := not_forall.mp hne
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_min (many hp hq h i hz) (many hq hp (fun j => (h j).symm) i (Ne.symm hz))

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
