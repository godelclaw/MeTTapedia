import Mathlib.Algebra.Field.ZMod
import Mettapedia.Combinatorics.WitnessRigidity.SymmetricClosure

/-!
# A prime-field test for pointwise polynomial closure

All calculations in the box test may use the prime field. To
descend from an extension field, apply an additive functional
nonzero on the value to be detected. Boolean monomials have values
zero or one so the functional passes through the expansion.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {n d j q : ℕ} {E : Set ℕ} {f : Finset ι → K}

variable {p : ℕ} {x y : Finset ι}

theorem additive_degree {L : Type*} [Field L] (u : K →+ L) (hf : DegreeLE f d) :
    DegreeLE (fun s => u (f s)) d := by
  obtain ⟨c,hc,rfl⟩ := representation hf
  have he : (fun s => u ((boolean K ι 1).apply c s)) = (boolean L ι 1).apply (u ∘ c) := by
    funext s
    simp only [Table.apply,map_sum]
    apply sum_congr rfl
    intro t _
    by_cases sub : t ⊆ s <;> simp [boolean,monomial,sub]
  rw [he]
  apply bounded_degree
  intro t ht
  simp only [Function.comp_apply,hc _ ht,map_zero]

theorem Separates.prime_field (p : ℕ) [Fact p.Prime] [CharP K p] :
    Separates K ι d E j ↔ Separates (ZMod p) ι d E j := by
  let e : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  constructor
  · rintro ⟨f,hf,z,x,hx,ne⟩
    let : Algebra (ZMod p) K := e.toAlgebra
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one (ZMod p) ne
    exact ⟨_,additive_degree u.toAddMonoidHom hf,
      fun y hy => by simp [z y hy],x,hx,by change u (f x) ≠ 0; rw [hu]; exact one_ne_zero⟩
  rintro ⟨f,hf,z,x,hx,ne⟩
  exact ⟨_,additive_degree e.toAddMonoidHom hf,fun y hy => by simp [z y hy],x,hx,
    fun eq => ne (e.injective (eq.trans (map_zero e).symm))⟩

omit [DecidableEq ι] in
theorem matching_permutation (h : x.card = y.card) :
    ∃ e : Equiv.Perm ι, x.map e.toEmbedding = y := by
  classical
  let b := equivOfCardEq h
  let e := Equiv.extendSubtype (p := (· ∈ x)) (q := (· ∈ y)) b
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  exact Equiv.extendSubtype_mem (p := (· ∈ x)) (q := (· ∈ y)) b a ha

theorem permute (hf : DegreeLE f d) (e : Equiv.Perm ι) :
    DegreeLE (fun x => f (x.map e.toEmbedding)) d := by
  apply pull_degree hf
  intro i
  have eq : (fun x : Finset ι => bit K i (x.map e.toEmbedding)) = bit K (e.symm i) := by
    funext x
    simp [bit]
  rw [eq]
  exact (LinearForm.bit _ _).cost.degree

/-- All Boolean points on which every degree-d polynomial zero on S vanishes. -/
def closure (K : Type*) [Field K] (d : ℕ) (S : Set (Finset ι)) : Set (Finset ι) :=
  {x | ∀ f : Finset ι → K, DegreeLE f d → (∀ y ∈ S, f y = 0) → f x = 0}

theorem outside :
    x ∉ closure K d {s | s.card ∈ E} ↔ Separates K ι d E x.card := by
  constructor
  · intro hn
    by_contra ng
    exact hn fun g hg z => by by_contra ne; exact ng ⟨g,hg,z,x,rfl,ne⟩
  rintro ⟨g,hg,z,y,hy,ne⟩ mem
  obtain ⟨e,map⟩ := matching_permutation hy.symm
  have b := mem _ (permute hg e) (fun u hu => z _ (by rw [card_map]; exact hu))
  exact ne (by simpa only [map] using b)

/-- A finite linear test for all unions of layers and all extension fields. -/
theorem closure_iff (p : ℕ) [Fact p.Prime] [CharP K p] :
    x ∈ closure K d {s | s.card ∈ E} ↔ ¬Witness (ZMod p) p (Fintype.card ι) d E x.card := by
  have eq := (outside (K := K) (d := d) (E := E) (x := x)).trans
    ((Separates.prime_field p).trans (separation_iff p rfl))
  exact (not_not.symm.trans (not_congr eq))

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
