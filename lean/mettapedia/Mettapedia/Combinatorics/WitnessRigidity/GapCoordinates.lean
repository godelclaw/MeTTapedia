import Mettapedia.Combinatorics.WitnessRigidity.GapAlphabet
import Mettapedia.Combinatorics.WitnessRigidity.GapSubcube

/-!
# A logarithmic number of bits on each directed edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section


variable {I : Type} [Fintype I] {G : I → I → Prop}
variable {L V K : Type*} [Fintype K] {D : ℕ}

def free (G : I → I → Prop) (x : Bits I) :=
  (univ : Finset ↥(arcs G)).filter (fun a => x a.val.1 = true ∧ x a.val.2 = true)

theorem free_count (G : I → I → Prop) (x : Bits I) :
    (free G x).card = (conflicts G x).card := by
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,mem_arcs.mp a.property,(mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro a ha
    obtain ⟨_,hg,h⟩ := mem_filter.mp ha
    exact ⟨⟨a,mem_arcs.mpr hg⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem free_eq (x : Bits I) (y d : Labels G L) :
    forget L (free G x) y = forget L (free G x) d ↔
      restriction G L x y = restriction G L x d := by
  rw [forget_eq,restriction_eq]
  apply forall_congr'
  intro a
  apply imp_congr_left
  simp only [free,mem_filter,mem_univ,true_and]
  cases x a.val.1 <;> cases x a.val.2 <;> simp

theorem short_decode (G : I → I → Prop)
    (e : Labels G (Bits (Fin (shortWidth D))) → V) (he : Function.Injective e)
    (F : K → Finset V) (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hk : Fintype.card K ≤ 2^(Fintype.card I / gapDenominator D)) :
    ∃ d, Separates (fun x => Isolation.Success
      (fiber (restriction G (Bits (Fin (shortWidth D)))) e d x) F)
      (fun j => e d ∈ F j) (Legal G) (near G (Fintype.card I / gapDenominator D)) := by
  have ha' : Fintype.card ↥(arcs G) ≤ 100 * Fintype.card I := by
    rwa [Fintype.card_coe]
  obtain ⟨d,hd⟩ := subcube_avoid e F _ (short_budget ha' hk)
  refine ⟨d,fun x k h => ⟨fun hx =>
    (Isolation.alone_success (fiber_alone (legal_injective _ hx) e d) F k).mp h,?_⟩⟩
  intro hk'
  by_contra hn
  have hu := (exposed_iff he).mpr ⟨hk',h⟩
  exact hd (free G x) (by rw [free_count]; exact Nat.lt_of_not_ge hn) k
    ⟨hk',fun y hy hh => hu.2 y hy ((free_eq _ _ _).mp hh)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
