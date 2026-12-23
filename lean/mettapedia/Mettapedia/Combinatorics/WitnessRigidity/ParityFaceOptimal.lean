import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceBatch

/-!
# All attainable parameter pairs have sharp examples for construction
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {Q : (I → Bool) → Finset I} {s : Finset I} {k : ℕ}

theorem full_savings (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hs : ∀ x, p x ≠ f x → Witness f d x s) :
    ∃ t : QueryTree I Bool Bool (Fintype.card I), Solves (Value f) t ∧
      saved (omitted t) = 2 * ((errors p f).card * d) := by
  obtain ⟨t,ht,he⟩ := two_stage f s
  refine ⟨t,ht,?_⟩
  rw [he,saved_eq hp h hc (record_leave _ _)]
  intro x hx
  obtain ⟨hh,hf⟩ := hs x ((mem_error x).mp hx)
  simp [leave,hf,hh]

theorem transfer_savings {O : Type*} [Nonempty O] {R : (I → Bool) → O → Prop}
    (hr : Transfers (Value f) R)
    {t : QueryTree I Bool Bool k} (ht : Solves (Value f) t) :
    ∃ u : QueryTree I Bool O k, Solves R u ∧ saved (omitted u) = saved (omitted t) := by
  obtain ⟨u,hu,hw⟩ := transfer hr ht
  exact ⟨u,hw,congrArg saved (funext fun x => congrArg (·ᶜ) (hu.trace x).symm)⟩

theorem label_mask {G : Type*} [AddCommGroup G] {a : I → G}
    (hp : Alternates p) (ha : Labels.Balanced a d) (i : I) :
    ∃ s, ∀ x, p x ≠ Labels.read a p x → Witness (Labels.read a p) d x s := by
  refine ⟨_,fun x hx => ⟨ha.count _ (ha.nonzero i),?_⟩⟩
  have hh : Labels.color a x = 0 := not_not.mp fun hn =>
    hx ((Labels.agree a p x).mpr hn)
  exact Labels.fiber hp ha x _ (Or.inl hh)

theorem attain [Nonempty I] (hp : Alternates p) {m : ℕ}
    (hm : Fintype.card I = (2^m - 1) * d) :
    ∃ f, Faced f d ∧ Extremal p f d ∧
      ∀ {O : Type*} [Nonempty O] (R : (I → Bool) → O → Prop), Transfers (Value f) R →
        ∃ t : QueryTree I Bool O (Fintype.card I), Solves R t ∧
          saved (omitted t) = 2 * ((errors p f).card * d) := by
  obtain ⟨a,ha⟩ := Labels.realize hm
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc := Labels.faced hp ha
  have h := Labels.extremal hp ha
  obtain ⟨s,hs⟩ := label_mask hp ha i
  obtain ⟨t,ht,he⟩ := full_savings hp h hc hs
  refine ⟨_,hc,h,?_⟩
  intro O _ R hr
  obtain ⟨u,hu,he'⟩ := transfer_savings hr ht
  exact ⟨u,hu,he'.trans he⟩

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
