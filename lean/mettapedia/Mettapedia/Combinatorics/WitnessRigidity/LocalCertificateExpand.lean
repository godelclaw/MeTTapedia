import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateBoth

/-!
# Replacing each reading by a randomized encoding

A deletion in the encoded record may hide any one original position.
All that is required of the auxiliary randomness is equality of the
remaining laws when that original position changes.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {P : (∀ i, A i) → Prop} {r s : ℕ}
variable {R K : Type*} [Fintype R] {u : R → ℝ} {B : K → Type*}
variable {enc : (∀ i, A i) → R → (∀ j, B j)}
variable {dec : (∀ j, B j) → (∀ i, A i)}

def expand (enc : (∀ i, A i) → R → (∀ j, B j)) (f : X → ∀ i, A i)
    (xr : X × R) := enc (f xr.1) xr.2

def tensor (p : X → ℝ) (u : R → ℝ) (xr : X × R) := p xr.1 * u xr.2

theorem tensor_law (hp : Law p) (hu : Law u) : Law (tensor p u) :=
  (independent hp hu).law hp

def Hides (u : R → ℝ) (enc : (∀ i, A i) → R → (∀ j, B j)) :=
  ∀ k, ∃ i, ∀ z w, omitAt i z = omitAt i w →
    Equal u u (omitAt k ∘ enc z) (omitAt k ∘ enc w)

theorem tensor_mean (p : X → ℝ) (u : R → ℝ) (a : X × R → ℝ) :
    mean (tensor p u) a = mean p (fun x => mean u (fun r => a (x,r))) := by
  simp [mean,tensor,Fintype.sum_prod_type,mul_sum,mul_assoc]

omit [Fintype I] in
theorem expand_deletions (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (he : Hides u enc) : Deletions (tensor p u) (tensor q u) (expand enc f) (expand enc g) := by
  intro k z
  obtain ⟨i,hi⟩ := he k
  obtain ⟨ρ,hρ,ha⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  rw [mass_event,mass_event,tensor_mean,tensor_mean,← hρ.left,← hρ.right]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (hρ.nn (x,y)).eq_or_lt with hz|hz
  · simp [← hz]
  have hw := hi (f x) (g y) (ha x y hz) z
  rw [mass_event,mass_event] at hw
  exact congrArg (fun t => ρ (x,y) * t) hw

omit [Fintype I] in
theorem expand_mean (p : X → ℝ) (hu : Law u) (f : X → ∀ i, A i) (a : (∀ i, A i) → ℝ)
    (h : ∀ z r, dec (enc z r) = z) :
    mean (tensor p u) (a ∘ dec ∘ expand enc f) = mean p (a ∘ f) := by
  rw [tensor_mean]
  simp only [Function.comp_apply,expand,h,mean_const hu]
  rfl

omit [Fintype I] in
theorem expand_bias (p : X → ℝ) (q : Y → ℝ) (hu : Law u) (P : (∀ i, A i) → Prop)
    (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (h : ∀ z r, dec (enc z r) = z) :
    bias (tensor p u) (tensor q u) (expand enc f) (expand enc g) (P ∘ dec) =
      bias p q f g P :=
  congrArg₂ (· - ·) (expand_mean p hu f (bit P) h) (expand_mean q hu g (bit P) h)

def Local (dec : (∀ j, B j) → (∀ i, A i)) (s : ℕ) :=
  ∀ i, ∃ U : Finset K, U.card ≤ s ∧
    ∀ z w, (∀ j ∈ U, z j = w j) → dec z i = dec w i

omit [Fintype I] [Fintype X] [Fintype Y] [Fintype R] in
theorem expand_certificates (hc : Bounded f g P r) (hd : Local dec s)
    (h : ∀ z a, dec (enc z a) = z) :
    Bounded (expand enc f) (expand enc g) (P ∘ dec) (r*s) := by
  choose U hu he using hd
  rintro ⟨x,a⟩ hx
  obtain ⟨S,hs,hS⟩ := hc x (by simpa [expand,h] using hx)
  refine ⟨S.biUnion U, (card_biUnion_le_card_mul S U _ (fun i _ => hu i)).trans
    (Nat.mul_le_mul_right _ hs),?_⟩
  rintro ⟨y,b⟩ hy
  simp only [Function.comp_apply,expand,h]
  apply hS
  intro i hi
  have hh := he i (enc (f x) a) (enc (g y) b)
    (fun j hj => hy j (mem_biUnion.mpr ⟨i,hi,hj⟩))
  simpa only [h] using hh

omit [Fintype I] in
theorem expand_separated (hp : Law p) (hq : Law q) (hu : Law u)
    (hs : ∀ x y, 0 < p x → 0 < q y → f x ≠ g y)
    (h : ∀ z a, dec (enc z a) = z) :
    gap (tensor p u) (tensor q u) (expand enc f) (expand enc g) = 1 := by
  apply separated_gap (tensor_law hp hu) (tensor_law hq hu)
  rintro ⟨x,a⟩ ⟨y,b⟩ hx hy he
  apply hs x y _ _ (by simpa [expand,h] using congrArg dec he)
  · exact (hp.nn x).lt_of_ne fun hz => by simp [tensor,← hz] at hx
  exact (hq.nn y).lt_of_ne fun hz => by simp [tensor,← hz] at hy

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
