import Mettapedia.Combinatorics.WitnessRigidity.SyndromeReserve

/-!
# An inclusion-maximal nonzero Boolean derivative

A backward pass computes the suffix sums, then a forward pass keeps
a difference exactly when it is nonzero at some remaining sum. The
final mixed difference is a nonzero constant on the entire residual
cube. This works over any field with any commutative additive monoid.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

variable {ι G K : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
  [Field K] [DecidableEq K] {c : ι → G} {g : G → K} {J S z : Finset ι}
  {l : List ι} {i : ι}

def reach (c : ι → G) : List ι → Finset G
  | [] => {0}
  | i :: l => reach c l ∪ (reach c l).image (c i + ·)

def delta (a : G) (g : G → K) (z : G) := g z - g (a + z)

def scan (c : ι → G) : List ι → (G → K) → Finset ι
  | [], _ => ∅
  | i :: l, g => if ∃ v ∈ reach c l, delta (c i) g v ≠ 0 then
      insert i (scan c l (delta (c i) g)) else scan c l g

def mixed (c : ι → G) (g : G → K) (J : Finset ι) (v : G) :=
  ∑ x ∈ J.powerset, (-1 : K)^x.card * g (total c x + v)

theorem reach_spec (c : ι → G) (h : l.Nodup) :
    reach c l = l.toFinset.powerset.image (total c) := by
  induction l with
  | nil => simp [reach,total]
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    have ne : i ∉ l.toFinset := by simpa
    rw [reach,ih d,List.toFinset_cons,powerset_insert,image_union,image_image,image_image]
    congr 1
    apply image_congr
    intro x hx
    exact (sum_insert (notMem_mono (mem_powerset.mp hx) ne) (f := c)).symm

omit [DecidableEq G] [DecidableEq K] in
theorem mixed_insert (c : ι → G) (g : G → K) (h : i ∉ J) (v : G) :
    mixed c g (insert i J) v = mixed c (delta (c i) g) J v := by
  rw [mixed,mixed,sum_powerset_insert h,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have n := notMem_mono (mem_powerset.mp hx) h
  rw [card_insert_of_notMem n,pow_succ,delta,total,total,sum_insert n,add_assoc]
  ring

theorem scan_sub (c : ι → G) (g : G → K) (l : List ι) :
    scan c l g ⊆ l.toFinset := by
  induction l generalizing g with
  | nil => simp [scan]
  | cons i l ih =>
    rw [scan,List.toFinset_cons]
    split
    · exact insert_subset_insert _ (ih _)
    exact (ih _).trans (subset_insert ..)

omit [DecidableEq G] [DecidableEq K] in
theorem skip (a : G) (small : J ⊆ S) (hz : z ⊆ S \ J)
    (miss : ∀ t ⊆ S, delta a g (total c t) = 0) :
    mixed c g J (a + total c z) = mixed c g J (total c z) := by
  apply sum_congr rfl
  intro x hx
  have sub := mem_powerset.mp hx
  obtain ⟨le,dis⟩ := subset_sdiff.mp hz
  have e := (sub_eq_zero.mp (miss (x ∪ z) (union_subset (sub.trans small) le))).symm
  rw [total_union c (dis.symm.mono_left sub)] at e
  rw [add_left_comm,e]

theorem scan_constant (h : l.Nodup) (nz : ∃ v ∈ reach c l, g v ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∀ z ⊆ l.toFinset \ scan c l g,
      mixed c g (scan c l g) (total c z) = b := by
  induction l generalizing g with
  | nil =>
    simp [reach] at nz
    exact ⟨g 0,nz,by simp [scan,mixed,total]⟩
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    have ne : i ∉ l.toFinset := by simpa
    rw [scan,List.toFinset_cons]
    split
    · rename_i keep
      obtain ⟨b,hb,e⟩ := ih d keep
      rw [insert_sdiff_insert,sdiff_insert_of_notMem ne]
      refine ⟨b,hb,?_⟩
      intro z hz
      rw [mixed_insert c g (notMem_mono (scan_sub ..) ne),e z hz]
    rename_i drop
    push Not at drop
    have live : ∃ v ∈ reach c l, g v ≠ 0 := by
      obtain ⟨v,hv,ng⟩ := nz
      rw [reach,mem_union] at hv
      rcases hv with a|a
      · exact ⟨v,a,ng⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp a
      exact ⟨t,ht,(sub_eq_zero.mp (drop t ht)).symm ▸ ng⟩
    obtain ⟨b,hb,e⟩ := ih d live
    rw [insert_sdiff_of_notMem _ (notMem_mono (scan_sub ..) ne)]
    refine ⟨b,hb,?_⟩
    intro z hz
    have u := subset_insert_iff.mp hz
    by_cases hi : i ∈ z
    · rw [← insert_erase hi,total,sum_insert (notMem_erase _ _)]
      have miss (t) (ht : t ⊆ l.toFinset) : delta (c i) g (total c t) = 0 :=
        drop _ (by rw [reach_spec c d]; exact mem_image_of_mem _ (mem_powerset.mpr ht))
      exact (skip _ (scan_sub ..) u miss).trans (e _ u)
    exact e z ((subset_insert_iff_of_notMem hi).mp hz)

theorem scan_sound {d : ℕ} (h : l.Nodup) (nz : ∃ v ∈ reach c l, g v ≠ 0)
    (deg : DegreeLE (fun x => g (total c x)) d) :
    (scan c l g).card ≤ d ∧ ∀ z ⊆ l.toFinset \ scan c l g,
      ∃ x ⊆ scan c l g, g (total c (x ∪ z)) ≠ 0 := by
  obtain ⟨b,hb,e⟩ := scan_constant h nz
  constructor
  · by_contra! gt
    apply hb
    rw [← e _ (empty_subset _)]
    simpa [mixed,total] using deg _ gt
  intro z hz
  by_contra! no
  apply hb
  rw [← e _ hz,mixed]
  apply sum_eq_zero
  intro x hx
  have sub := mem_powerset.mp hx
  have dis := (subset_sdiff.mp hz).2.symm.mono_left sub
  rw [← total_union c dis,no x sub,mul_zero]

/-- Scanning the indicator of one reachable target requires at most
twice the dimension as many selected coordinates. -/
theorem scan_target [Fintype ι] {V : Type*} [AddCommGroup V] [DecidableEq V] [Module F V]
    [Module.Finite F V] {c : ι → V} (h : l.Nodup) {v : V} (hv : v ∈ reach c l) :
    let J := scan c l (fun z => if z = v then (1:F) else 0)
    J.card ≤ 2 * Module.finrank F V ∧
      ∀ z ⊆ l.toFinset \ J, ∃ x ⊆ J, total c (x ∪ z) = v := by
  let e := (Module.finBasis F V).equivFun
  let a := fun j i => e (c i) j
  let f (z : V) := if z = v then (1:F) else 0
  have eq : (fun x => f (total c x)) = system a (e v) := by
    funext x
    have same : (∀ j, (∑ i ∈ x, a j i) = e v j) ↔ total c x = v := by
      rw [← e.injective.eq_iff,total,map_sum,funext_iff]
      simp only [Finset.sum_apply, a]
    simp only [system,same,f]
  have deg : DegreeLE (fun x => f (total c x)) (2 * Module.finrank F V) := by
    rw [eq]
    simpa using system_degree a (e v)
  simpa [f] using scan_sound h (g := f) ⟨v,hv,by simp [f]⟩ deg

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
