import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskHistory

/-!
# One fixed matching and one choice of counts suffice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}
variable {ℓ : ℕ} {f : Mask (I × I)}

abbrev Index (I : Type*) [Fintype I] := Fin (Fintype.card (I × I) + 1)

def size (H : Finset (I × I)) : Index I :=
  ⟨H.card,Nat.lt_succ_of_le (card_le_univ H)⟩

def profile (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) := (size (cuts G H d a c x),size (lit G H d a c x))

def factorCount (I : Type*) [Fintype I] : ℝ := 16 * Fintype.card (Index I × Index I)

theorem choose_mask (hm : ∀ x, 0 ≤ m x) (hn : a ≠ c) (hg : ∀ x, P x → Good G H d a c r ℓ x) :
    ∃ f : Mask (I × I), ∃ Q : Bits I → Prop,
      bulk m P ≤ 16 * (16 / 15)^r * bulk m Q ∧
      ∀ x, Q x → Valid G (partOf H f 0) d a c r ℓ x := by
  obtain ⟨f,hf⟩ := many hm (by positivity : 0 ≤ (16:ℝ) * (16/15)^r)
    (choices G H d a c r ℓ) (P := P) (fun x hx => (hg x hx).abundant hn)
  exact ⟨f,_,hf,fun x hx => (hg x hx.1).valid hx.2⟩

theorem choose_profile (hm : ∀ x, 0 ≤ m x) (hn : a ≠ c)
    (hg : ∀ x, P x → Good G H d a c r ℓ x) (hb : 0 < bulk m P) :
    ∃ K ⊆ H, ∃ (h e : ℕ) (Q : Bits I → Prop),
      bulk m P ≤ factorCount I * (16 / 15)^r * bulk m Q ∧
      16 * (2 * e) + (960 * r + ℓ) ≤ 16 * h ∧
      ∀ x, Q x → Direct G K d a c h e x := by
  obtain ⟨f,R,hd,hR⟩ := choose_mask hm hn hg
  let K := partOf H f 0
  obtain ⟨⟨a₁,a₂⟩,hp⟩ := single hm R (profile G K d a c)
  let Q x := R x ∧ profile G K d a c x = (a₁,a₂)
  have he : bulk m P ≤ factorCount I * (16 / 15)^r * bulk m Q := by
    refine hd.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_)
    unfold factorCount Q
    ring
  have hh (x : Bits I) (hx : Q x) :
      (cuts G K d a c x).card = a₁.val ∧ (lit G K d a c x).card = a₂.val :=
    ⟨congrArg (fun t => t.1.val) hx.2,congrArg (fun t => t.2.val) hx.2⟩
  refine ⟨K,filter_subset _ _,a₁.val,a₂.val,Q,he,?_,?_⟩
  · have hh' : 0 < bulk m Q := by
      by_contra! hz
      have hh := le_antisymm hz (bulk_pos hm _)
      rw [hh,mul_zero] at he
      exact hb.not_ge he
    obtain ⟨x,_,hx⟩ := from_bulk hh'
    rw [← (hh x hx).1,← (hh x hx).2]
    exact (hR x hx.1).2.2
  · intro x hx
    exact ⟨(hR x hx.1).1,(hR x hx.1).2.1,(hh x hx).1,(hh x hx).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
