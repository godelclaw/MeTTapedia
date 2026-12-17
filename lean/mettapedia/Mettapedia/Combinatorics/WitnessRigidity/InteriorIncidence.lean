import Mettapedia.Combinatorics.WitnessRigidity.InteriorSample

/-!
# Counting independent samples in each positive restriction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


variable {D : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem interpolate_le (U : Submodule F (Finset ι → F))
    (h : ∀ a : D → F, ∃ u ∈ U, ∀ x : D, u x = a x) :
    D.card ≤ finrank F U ∧ (finrank F U ≤ D.card → ∀ u ∈ U, ZeroOn D u → u = 0) := by
  let L : U →ₗ[F] (D → F) := (LinearMap.funLeft F F Subtype.val).comp U.subtype
  have sur : Function.Surjective L := by
    intro a
    obtain ⟨u,hu,e⟩ := h a
    exact ⟨⟨u,hu⟩,funext e⟩
  have d := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe] at d
  refine ⟨by omega,fun t u hu z => ?_⟩
  have v : (⟨u,hu⟩ : U) ∈ LinearMap.ker L :=
    LinearMap.mem_ker.mpr (funext fun x => z x x.property)
  rw [Submodule.finrank_eq_zero.mp (show finrank F (LinearMap.ker L) = 0 by omega),
    Submodule.mem_bot] at v
  exact congrArg Subtype.val v

def atBit (D : Finset (Finset ι)) (i : ι) := D.filter (fun x => i ∈ x)

theorem HighSample.localize (a : HighSample V Y D) (i : ι) :
    (atBit D i).card ≤ countAt V i ∧
    (countAt V i ≤ (atBit D i).card → ∀ u ∈ V, ZeroOn (atBit D i) u → cut F i true u = 0) := by
  classical
  have v : ∀ g : (atBit D i) → F, ∃ u ∈ V.map (cut F i true), ∀ x : atBit D i, u x = g x := by
    intro g
    obtain ⟨u,hu,e⟩ := a.can (fun x => if h : x.val ∈ atBit D i then g ⟨x,h⟩ else 0)
    refine ⟨_,⟨u,hu,rfl⟩,fun x => ?_⟩
    obtain ⟨hx,l⟩ := mem_filter.mp x.property
    rw [cut_apply,ite_eq_left (show onSide i true x by simp [onSide,l])]
    simpa [x.property] using e ⟨x,hx⟩
  have t := interpolate_le _ v
  refine ⟨t.1,fun small u hu z => t.2 small _ ⟨u,hu,rfl⟩ (fun x hx => ?_)⟩
  simp [cut_apply,z x hx]

omit [Fintype ι] in
theorem sum_labels (D : Finset (Finset ι)) (Y : Finset ι) :
    ∑ i ∈ Y, (atBit D i).card = ∑ x ∈ D, (x ∩ Y).card := by
  simp only [atBit,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

theorem incidence_le (a : HighSample V Y D) (cap : ∀ i ∈ Y, countAt V i ≤ n) :
    D.card * (Y.card - 2) ≤ Y.card * n := by
  have v : ∑ i ∈ Y, (atBit D i).card ≤ ∑ _ ∈ Y, n :=
    sum_le_sum fun i hi => (a.localize i).1.trans (cap i hi)
  have w : ∑ _ ∈ D, (Y.card - 2) ≤ ∑ x ∈ D, (x ∩ Y).card := by
    refine sum_le_sum (fun x hx => ?_)
    have := (mem_filter.mp (a.high hx)).2
    omega
  rw [sum_labels] at v
  simpa using w.trans v

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
