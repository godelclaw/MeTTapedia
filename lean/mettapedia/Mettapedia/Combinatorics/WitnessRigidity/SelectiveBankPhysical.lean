import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankError
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankInterface
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankFormula

/-!
# A bounded-error selector with a fixed set of possible fallback answers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n : ℕ}

theorem terms (b : Bank (Arc G) m h) (e : Names G m h ↪ W) : PositiveTerms (holds b e) := by
  rintro w ⟨x,hx⟩
  rcases hx with rfl|⟨c,rfl,_⟩
  · exact ⟨∅,by simp [holds]⟩
  refine ⟨univ.filter fun i => uses b i c,?_⟩
  simp [active]

structure Physical (G : I → I → Prop) (m r : ℕ) (z : Tag Y ↪ Bits Z)
    (F : Index (Bits Y) m → Finset (Bits Y)) (d : Bits Y)
    (a : Scheme Y I) (p : Wiring I (Address n Z)) : Prop where
  valid : ∀ S : Finset (Bits Y), S.Nonempty → ∃ j, Success (· ∈ S) F j
  layout : a.size ≤ n ∧ a.uses = univ.toList ∧ p.Separate univ
  domain : ∀ x, dom z n (p.bit x)
  terms : PositiveTerms (fun x => sat z n (p.bit x))
  promise : Promise G (fun x => sat z n (p.bit x)) F d
  unique : ∀ x, Legal G x → Alone (sat z n (p.bit x)) d
  count : (positives d F).card = width m
  coins : 0 < Fintype.card (Coins G m r)
  select : ∃ f : Coins G m r → Bits I → Index (Bits Y) m,
    (∀ w, p.Batch (f w) (4*threshold r)) ∧ ∀ x,
      4*(univ.filter fun w => ¬Success (sat z n (p.bit x)) F (f w x)).card ≤
        Fintype.card (Coins G m r)

theorem physical (ha : (arcs G).card ≤ 100 * Fintype.card I) (hd : 0 < (arcs G).card)
    (hm : 14 ≤ m) (hh : 2*m ≤ r*h) (hv : Fintype.card I ≤ 2*2^m)
    (e : Names G m h ↪ Bits Y) (z : Tag Y ↪ Bits Z)
    (hn : capacity (Fintype.card I) (Fintype.card (Cell G m h)) (Fintype.card Y) ≤ n) :
    ∃ (a : Scheme Y I) (p : Wiring I (Address n Z)),
      Physical G m r z (filters e) (e none) a p := by
  have : Nonempty (Arc G) := Fintype.card_pos_iff.mp (by simpa only [Arc,Fintype.card_coe] using hd)
  have : NeZero (width m) := ⟨(width_pos hm).ne'⟩
  have ht : 0 < h := by
    by_contra! h'
    have : h = 0 := by omega
    rw [this,mul_zero] at hh
    omega
  obtain ⟨b,hb⟩ := exists_good (events G) hm hh hv (by simp [Bits])
  obtain ⟨a,p,hs,hu,_,_,hp,hw⟩ := realize b e ht z hn
  have he (x y) := (hw x).2 y
  have er : (fun x => sat z n (p.bit x)) = holds b e := by
    funext x y
    exact propext (he x y)
  have he' (x) : sat z n (p.bit x) = holds b e x := congrFun er x
  refine ⟨a,p,?_,⟨hs,hu,hp⟩,fun x => (hw x).1,?_,?_,?_,positive_count e,
    Fintype.card_pos,run r e,physical_reads he,?_⟩
  · exact valid hm e (fun S y => y ∈ S)
  · rw [er]
    exact terms _ _
  · rw [er]
    exact ⟨fun _ => Or.inl rfl,unique ht (ArcSample.blank_legal _),
      fun _ _ hk hs => (separation ha ht hb e _ _ hs).2 hk⟩
  · intro x hx
    rw [he']
    exact unique ht hx
  intro x
  rw [he']
  exact pointwise hb e x

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
