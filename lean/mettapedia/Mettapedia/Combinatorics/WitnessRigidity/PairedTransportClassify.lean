import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportPairing

/-!
# Characterizing full-saving systems of pair observations by embedded matchings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


open ObservationLaw

variable {I X : Type*} [Fintype I] [Fintype X] {Z : I → Type*}
variable {p q : X → ℝ} {f : ∀ i, X → Z i}

def place (a : live p ≃ live q) (w : Bool × live p) : X :=
  if w.1 then (a w.2).val else w.2.val

theorem place_inj (ha : Apart p q) (a : live p ≃ live q) :
    Function.Injective (place a) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  cases b <;> cases c <;> simp [place] at h
  · rw [h]
  · exact (different_sides ha _ _ h).elim
  · exact (different_sides ha _ _ h.symm).elim
  rw [h]

omit [Fintype I] in
theorem model (hp : Law p) (hq : Law q) [Nonempty I]
    (he : ∀ i, Equal p q (f i) (f i)) (hu : UniqueHit f f p q)
    (hl : ∀ i, Function.Injective (fun x : live p => f i x.val))
    (hr : ∀ i, Function.Injective (fun x : live q => f i x.val)) :
    ∃ (σ : Palette I (live p)) (a : live p ≃ live q), Simple σ ∧
      ∀ i x y, errors f f i (place a x) (place a y) = views σ i x y := by
  choose e he' using fun i => bijection hp hq (he i) (hl i) (hr i)
  obtain ⟨j⟩ := ‹Nonempty I›
  let a := e j
  let σ : Palette I (live p) := fun i => (e i).trans a.symm
  have hh (i : I) (x : Bool × live p) : f i (place a x) = f i (reading σ i x).val := by
    rcases x with ⟨b,x⟩
    cases b
    · rfl
    simpa [place,reading,σ] using (he' i ((e i).symm (a x))).symm
  refine ⟨σ,a,?_,?_⟩
  · intro x i k hx
    have hu' : e i x = e k x := a.symm.injective hx
    exact hu _ _ (mem_filter.mp x.property).2 (mem_filter.mp (e i x).property).2
      i k (he' i x) (by rw [hu']; exact he' k x)
  intro i x y
  have hi : f i (reading σ i x).val = f i (reading σ i y).val ↔
      reading σ i x = reading σ i y := (hl i).eq_iff
  simp only [errors,views,miss,hh,hi]
  split_ifs <;> rfl

theorem pairs_model (hp : Law p) (hq : Law q) (hk : 1 < Fintype.card I)
    (hf : ∀ i, Pairs (f i))
    (hs : saving (errors f f) p q = (Fintype.card I : ℝ)-1) :
    ∃ (σ : Palette I (live p)) (g : Bool × live p → X),
      Simple σ ∧ Function.Injective g ∧
        ∀ i x y, errors f f i (g x) (g y) = views σ i x y := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hk
  let _ := (show Nonempty I from ⟨i⟩)
  obtain ⟨he,hu⟩ := (full_saving hp hq hk).mp hs
  have ha : Apart p q := fun x hx hy => hij (hu _ _ hx hy i j rfl rfl)
  have ha' : Apart q p := fun x hx hy => ha x hy hx
  obtain ⟨σ,a,hm,hw⟩ := model hp hq he hu
    (fun k => single_side hp hq (he k) ha (hf k))
    (fun k => single_side hq hp (he k).symm ha' (hf k))
  exact ⟨σ,place a,hm,place_inj ha _,hw⟩

theorem pairs_lower (hp : Law p) (hq : Law q) (hk : 1 < Fintype.card I)
    (hf : ∀ i, Pairs (f i))
    (hs : saving (errors f f) p q = (Fintype.card I : ℝ)-1) {r : ℕ} (hr : 0 < r) :
    Witness (errors f f) r := by
  let _ := inhabited_support hp
  obtain ⟨σ,g,hm,hg,hw⟩ := pairs_model hp hq hk hf hs
  exact (witness hm hk hr).embed hg hw

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
