import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionLoss

/-!
# Exact nonadaptive support cost on the image of a bit wiring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I J O : Type*} {p : Wiring I J} {U : Finset I}
variable {f : Bits I → O} {n : ℕ}

def Local (f : Bits I → O) (U : Finset I) :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

def Batch (p : Wiring I J) (f : Bits I → O) (n : ℕ) :=
  ∃ S : Finset J, S.card ≤ n ∧ ∃ g : (↥S → Bool) → O,
    ∀ x, g (fun j => p.bit x j.val) = f x

def Factors (p : Wiring I J) (f : Bits I → O) :=
  ∀ x y, p.bit x = p.bit y → f x = f y

theorem Batch.factors (h : Batch p f n) : Factors p f := by
  obtain ⟨S,_,g,hg⟩ := h
  intro x y he
  rw [← hg,← hg,he]

theorem Batch.localize (h : Batch p f n) : ∃ U : Finset I, U.card ≤ n ∧ Local f U := by
  obtain ⟨S,hs,g,hg⟩ := h
  have ha := (card_filter_le S fun j => p.tap j ≠ none).trans hs
  refine ⟨p.support S,(Nat.le_add_right _ _).trans ((p.account S).le.trans ha),?_⟩
  intro x y he
  rw [← hg,← hg]
  congr 1
  funext j
  unfold bit
  cases h : p.tap j.val with
  | none => rfl
  | some i =>
    simp only [he i ((p.mem_support S i).mpr ⟨j.val,j.property,h⟩)]

def recover (p : Wiring I J) (w : Bits J) (i : I) :=
  if h : ∃ j, p.tap j = some i then w h.choose ^^ p.mask h.choose else false

theorem recovered (p : Wiring I J) (x : Bits I) :
    p.bit (p.recover (p.bit x)) = p.bit x := by
  funext j
  unfold bit
  cases h : p.tap j with
  | none => rfl
  | some i =>
    have hh : ∃ j, p.tap j = some i := ⟨j,h⟩
    change (p.recover (p.bit x) i ^^ p.mask j) = (x i ^^ p.mask j)
    rw [recover,dite_eq_left hh]
    simp [bit,hh.choose_spec]

theorem Factors.batch (hp : Factors p f) (hu : Local f U) : Batch p f U.card := by
  let V := U.filter fun i => ∃ j, p.tap j = some i
  have hv (i : ↥V) : ∃ j, p.tap j = some i.val := (mem_filter.mp i.property).2
  let S := (univ : Finset ↥V).image (fun i => (hv i).choose)
  let fill (z : ↥S → Bool) : Bits J := fun j => if hj : j ∈ S then z ⟨j,hj⟩ else false
  refine ⟨S,card_image_le.trans ?_,fun z => f (p.recover (fill z)),?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact card_filter_le _ _
  · intro x
    refine Eq.trans (hu _ (p.recover (p.bit x)) ?_) (hp _ x (p.recovered x))
    intro i hi
    unfold recover
    split
    · next hj =>
      have he : hj.choose ∈ S := mem_image.mpr
        ⟨⟨i,mem_filter.mpr ⟨hi,hj⟩⟩,mem_univ _,rfl⟩
      simp [fill,he]
    · rfl

theorem batch_iff : Batch p f n ↔ Factors p f ∧ ∃ U : Finset I, U.card ≤ n ∧ Local f U := by
  refine ⟨fun h => ⟨h.factors,h.localize⟩,?_⟩
  rintro ⟨hp,U,hs,hu⟩
  obtain ⟨S,hS,h⟩ := hp.batch hu
  exact ⟨S,hS.trans hs,h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
