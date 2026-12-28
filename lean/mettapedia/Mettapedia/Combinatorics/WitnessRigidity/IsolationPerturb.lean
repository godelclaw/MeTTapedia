import Mettapedia.Combinatorics.WitnessRigidity.IsolationPaired

/-!
# Uniform obstruction to decoding nearby CNFs from an arbitrary successful index
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] {b c : ℕ}

def Close (c : ℕ) (A B : CNF Y) :=
  (A \ B).card ≤ c ∧ (B \ A).card ≤ c

def extraBits (n b c : ℕ) := b + 2*n*c + 2*n*c

abbrev Restricted (Y : Type*) [Fintype Y] (b c : ℕ) :=
  Gated (Window Y c) (Fintype.card Y) (extraBits (Fintype.card Y) b c)

abbrev Combined (Y : Type*) [Fintype Y] (b c : ℕ) :=
  Restricted Y b c × Restricted Y b c

def restrictedCount (n b c : ℕ) := (2*n+1)^(2*c) * ((n+2) * (8*(extraBits n b c+1)))

theorem card_restricted (Y : Type*) [Fintype Y] (b c : ℕ) :
    Fintype.card (Restricted Y b c) = restrictedCount (Fintype.card Y) b c := by
  simp only [Restricted,Gated,Menu,Fintype.card_prod,Fintype.card_fin,card_window,
    restrictedCount,two_mul c,pow_add,mul_assoc]

theorem card_combined (Y : Type*) [Fintype Y] (b c : ℕ) :
    Fintype.card (Combined Y b c) = (restrictedCount (Fintype.card Y) b c)^2 := by
  unfold Combined
  rw [Fintype.card_prod,card_restricted,sq]

theorem card_descriptions (Y : Type*) [Fintype Y] (c : ℕ) (hx : Fintype.card X ≤ 2^b) :
    Fintype.card (X × Window Y c × Window Y c) ≤ 2^(extraBits (Fintype.card Y) b c) := by
  have hw : Fintype.card (Window Y c) ≤ 2^(2*Fintype.card Y*c) := by
    rw [card_window,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
  rw [Fintype.card_prod,Fintype.card_prod,extraBits,pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul hx (Nat.mul_le_mul hw hw)

/-- Covers all ordered pairs of descriptions, including the diagonal.
Repeated descriptions, tautological clauses and empty formulas are permitted. -/
theorem perturb (c : ℕ) (A : X → CNF Y) (hx : Fintype.card X ≤ 2^b) :
    ∃ F : Combined Y b c → Finset (Bits Y),
      (∀ j, DoubleAffine (F j)) ∧ Valid (model ∘ A) F ∧
        ∀ x z, (∃ y, model (A x) y) → (∃ y, model (A z) y) → Close c (A x) (A z) →
          Together (model (A x)) (model (A z)) F := by
  obtain ⟨F,hf,hp⟩ := paired (model ∘ A) inside affine_inside (card_descriptions Y c hx)
  have he (x z : X) (h : (A x \ A z).card ≤ c) :
      Protected inside (model (A x)) (model (A z)) (U := Window Y c) :=
    fun _ hy => protect hy h
  have ht (x z : X) (ha : ∃ y, model (A x) y) (hb : ∃ y, model (A z) y)
      (h : Close c (A x) (A z)) :=
    hp x z ha hb (he x z h.1) (he z x h.2)
  refine ⟨F,hf,?_,ht⟩
  intro x ha
  obtain ⟨k,hk,_⟩ := ht x x ha ha (by simp [Close])
  exact ⟨k,hk⟩

/-- If there is a common model, even single affine columns suffice. -/
theorem perturb_common (c : ℕ) (A : X → CNF Y) (hx : Fintype.card X ≤ 2^b) :
    ∃ H : Restricted Y b c → Finset (Bits Y),
      (∀ j, Affine (H j)) ∧ Valid (model ∘ A) H ∧
        ∀ x z, (∃ y, model (A x) y ∧ model (A z) y) → Close c (A x) (A z) →
          Together (model (A x)) (model (A z)) H := by
  obtain ⟨H,hf,hi⟩ := gated (model ∘ A) inside affine_inside (card_descriptions Y c hx)
  have ht (x z : X) (he : ∃ y, model (A x) y ∧ model (A z) y)
      (h : Close c (A x) (A z)) : Together (model (A x)) (model (A z)) H := by
    obtain ⟨y,hya,hyb⟩ := he
    obtain ⟨u,hu,hu'⟩ := protect hya h.1
    obtain ⟨v,hv,hv'⟩ := protect hyb h.2
    obtain ⟨j,hj,hg⟩ := hi x u v y hya hu hv
    refine ⟨j,hj,?_⟩
    obtain ⟨w,⟨hw,hw'⟩,uniq⟩ := hj
    exact ⟨w,⟨hv' w (mem_inter.mp (hg hw')).2 hw,hw'⟩,fun a ha =>
      uniq a ⟨hu' a (mem_inter.mp (hg ha.2)).1 ha.1,ha.2⟩⟩
  refine ⟨H,hf,?_,ht⟩
  rintro x ⟨y,hy⟩
  obtain ⟨k,hk,_⟩ := ht x x ⟨y,hy,hy⟩ (by simp [Close])
  exact ⟨k,hk⟩

theorem any_index_fails (A : X → CNF Y) (hx : Fintype.card X ≤ 2^b) (c : ℕ) :
    ∃ F : Combined Y b c → Finset (Bits Y),
      (∀ j, DoubleAffine (F j)) ∧ Valid (model ∘ A) F ∧
      ∀ (p : Bits I → X) (P : Bits I → Prop) x z, P x → ¬ P z →
      (∃ y, model (A (p x)) y) → (∃ y, model (A (p z)) y) →
        Close c (A (p x)) (A (p z)) →
          ¬ ∃ yes, Decodes (fun w => Success (model (A (p w))) F) yes P := by
  obtain ⟨F,hf,hv,ht⟩ := perturb c A hx
  refine ⟨F,hf,hv,?_⟩
  intro p P x z h hn ha hb hc hd
  obtain ⟨k,hk,hk'⟩ := ht _ _ ha hb hc
  exact hn ((decodes_iff _ _).mp hd x z k hk hk' h)

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
