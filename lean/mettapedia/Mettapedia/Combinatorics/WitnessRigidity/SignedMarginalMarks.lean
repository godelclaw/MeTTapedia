import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalAlternatives
import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalTuples

/-!
# Six marks versus a sum of monochromatic edge costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {k N : ℕ} {r : Counts V A} {z : (V → A) → ℤ}
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω A} {m : Ω → ℕ}
variable {read : Finset V → (V → A) → Ω}

variable [DecidableEq A] [DecidableRel G.Adj]

def mark (s : Finset (V × A)) (x : V → A) : ℤ := if ∀ a ∈ s, x a.1 = a.2 then 1 else 0

def fee (G : SimpleGraph V) [DecidableRel G.Adj] (e : (V × V) × A) (a : V → A) : ℤ :=
  if G.Adj e.1.1 e.1.2 then mark {(e.1.1,e.2),(e.1.2,e.2)} a else 0

theorem mark_local (s : Finset (V × A)) : Local (s.image Prod.fst) (mark s) := by
  intro a b h
  have he (c : V × A) (hc : c ∈ s) : a c.1 = b c.1 := h _ (mem_image_of_mem Prod.fst hc)
  unfold mark
  congr 1
  exact propext ⟨fun ha c hc => (he c hc).symm.trans (ha c hc),
    fun hb c hc => (he c hc).trans (hb c hc)⟩

theorem fee_local (x y : V) (c : A) : Local {x,y} (fee G ((x,y),c)) := by
  intro a b h
  simp [fee,mark,h x (by simp),h y (by simp)]

theorem fee_zero (x y : V) (c : A) (a : V → A) (h : Proper G {x,y} a) :
    fee G ((x,y),c) a = 0 := by
  by_cases e : G.Adj x y
  · have hh := h x (by simp) y (by simp) e
    have hc (he : a x = c) : a y ≠ c := fun ht => hh (he.trans ht.symm)
    simp [fee,e,mark]
    exact hc
  · simp [fee,e]

theorem Legal.marks (hz : Legal G k z) (hk : 2 ≤ k) :
    ¬ ∃ (b t : ℕ) (y : Finset (V × A) → ℕ), 0 < b ∧ ∀ x : V → A,
      (b : ℤ) + (∑ s, (y s : ℤ) * (if s.card = k then mark s x else 0)) =
        (t : ℤ) * (∑ e, fee G e x) := by
  rintro ⟨b,t,y,hb,h⟩
  apply hz.alternative (fun s x => if s.card = k then mark s x else 0) (fee G)
    _ _ (Nat.cast_pos.mpr hb) y (fun _ => (t : ℤ))
  · intro x
    rw [h x,mul_sum]
  · intro s
    by_cases he : s.card = k
    · refine ⟨s.image Prod.fst,card_image_le.trans he.le,?_,?_⟩
      · simpa only [he,ite_true] using mark_local s
      · intro a _
        unfold mark
        split_ifs <;> decide
    · exact ⟨∅,by simp,fun _ _ _ => by simp [he],fun _ _ => by simp [he]⟩
  · rintro ⟨⟨x,y⟩,c⟩
    exact ⟨{x,y},pair_size hk x y,fee_local x y c,fee_zero x y c⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
