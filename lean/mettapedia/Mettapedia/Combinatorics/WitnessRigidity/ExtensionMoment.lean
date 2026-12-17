import Mettapedia.Combinatorics.WitnessRigidity.IntegerMoment
import Mettapedia.Combinatorics.WitnessRigidity.FairError
import Mettapedia.Combinatorics.WitnessRigidity.StabilityScale
import Mettapedia.Combinatorics.WitnessRigidity.ThreeExtensions

/-!
# Integer moments of the number of extensions

After affine recovery the count at a visible word is a sum of indicator
tests of the projected polynomial. Summing over the extra bits does not
increase the degree bound modulo powers of three.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {Y S y B D : Finset ι} {r j : ℕ}

def counts (f : Finset ι → F) (Y x : Finset ι) := (cell f Y x).card

theorem projected_count (a : AffineProjection f S) (hs : Y ⊆ S) (hy : y ⊆ Y) :
    counts f Y y =
      ((S \ Y).powerset.filter fun z => projected f S (z ∪ y) ≠ 0).card := by
  apply card_bij (fun x _ => x ∩ (S \ Y))
  · intro x hx
    obtain ⟨nz,e⟩ := mem_cell.mp hx
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(a.extension _).mpr ⟨x,nz,?_⟩⟩
    ext j
    have := fun u => @hs u
    subst y
    simp only [mem_inter,mem_union,mem_sdiff]
    grind
  · intro x hx z hz e
    apply a.injective (mem_cell.mp hx).1 (mem_cell.mp hz).1
    have he := (mem_cell.mp hx).2.trans (mem_cell.mp hz).2.symm
    dsimp only
    rw [← sdiff_union_of_subset hs,inter_union_distrib_left,inter_union_distrib_left,e,he]
  intro z hz
  obtain ⟨sub,ne⟩ := mem_filter.mp hz
  have sub := mem_powerset.mp sub
  obtain ⟨x,nz,e⟩ := (a.extension _).mp ne
  have eq (j) := Finset.ext_iff.mp e j
  simp only [mem_inter,mem_union] at eq
  have le : ∀ j ∈ z, j ∈ S ∧ j ∉ Y := fun j u => mem_sdiff.mp (sub u)
  have ys : ∀ j ∈ y, j ∈ Y := fun _ h => hy h
  have sy : ∀ j ∈ Y, j ∈ S := fun _ h => hs h
  refine ⟨x,mem_cell.mpr ⟨nz,?_⟩,?_⟩
  · ext j
    simp only [mem_inter]
    grind
  ext j
  simp only [mem_inter,mem_sdiff]
  grind

def present (x : F) : ℤ := if x ≠ 0 then 1 else 0

theorem count_sum (a : AffineProjection f S) (hs : Y ⊆ S) (hy : y ⊆ Y) :
    (counts f Y y : ℤ) =
      ∑ z ∈ (S \ Y).powerset, present (projected f S (z ∪ y)) := by
  rw [projected_count a hs hy]
  simp only [present,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem counts_dvd (a : AffineProjection f S) (hs : Y ⊆ S)
    (hd : DegreeLE (projected f S) r) (sub : B ∪ D ⊆ Y) (gap : 2*j*r < D.card) :
    (3:ℤ)^j ∣ ∑ x ∈ D.powerset, (-1:ℤ)^x.card * (counts f Y (B ∪ x) : ℤ) := by
  have e (x) (hx : x ∈ D.powerset) :
      (-1:ℤ)^x.card * (counts f Y (B ∪ x) : ℤ) =
        ∑ z ∈ (S \ Y).powerset, (-1:ℤ)^x.card * present (projected f S ((z ∪ B) ∪ x)) := by
    have s := union_subset_union (Subset.refl B) (mem_powerset.mp hx)
    rw [count_sum a hs (s.trans sub),mul_sum]
    simp only [union_assoc]
  rw [sum_congr rfl e,sum_comm]
  exact dvd_sum (fun z _ => residue_dvd hd (z ∪ B) j present gap)


variable {i : ι} {q : Finset ι → ℕ}

theorem OneEdge.dvd (b : OneEdge B D (counts f Y) i y)
    (a : AffineProjection f S) (hs : Y ⊆ S) (hd : DegreeLE (projected f S) r)
    (sub : B ∪ D ⊆ Y) (gap : 2*j*r < D.card) :
    (3:ℤ)^j ∣ delta B (counts f Y) i y := by
  have eq := b.coeff (fun z => (counts f Y (B ∪ z) : ℤ)) (fun _ _ => rfl)
  rw [Int.cast_id] at eq
  have h := counts_dvd a hs hd sub gap
  rw [eq] at h
  have e := dvd_mul_of_dvd_right h ((-1:ℤ)^y.card)
  simpa only [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using e

theorem Minimal.error_dvd (h : Minimal B D q (counts f Y))
    (c : Conflict B D q (counts f Y)) (a : AffineProjection f S) (hs : Y ⊆ S)
    (hd : DegreeLE (projected f S) r) (sub : B ∪ D ⊆ Y) (gap : 2*j*r < D.card) :
    (3:ℤ)^j ∣ error B D q (counts f Y) := by
  obtain ⟨i,x,y,u,b⟩ := h.witness c
  rw [h.error_eq u b]
  exact dvd_mul_of_dvd_right (b.dvd a hs hd sub gap) _

theorem OneEdge.size (b : OneEdge B D (counts f Y) i y)
    (p : Pivot f Y) (a : AffineProjection f S) (hs : Y ⊆ S)
    (hd : DegreeLE (projected f S) r) (sub : B ∪ D ⊆ Y)
    (bound : ∀ x, (cell f Y x).card ≤ 3^j) : D.card ≤ 2*j*r := by
  by_contra! gap
  apply b.nonzero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (b.dvd a hs hd sub gap)
  rw [Int.natAbs_pow,show (3:ℤ).natAbs = 3 by decide]
  obtain ⟨hb,hd'⟩ := union_subset_iff.mp sub
  have he := b.edge.1.trans hd'
  have e := card_pos.mpr (p.nonempty (union_subset hb he))
  have g := card_pos.mpr (p.nonempty (union_subset hb
    (insert_subset_iff.mpr ⟨hd' b.free,he⟩)))
  have a₁ := bound (B ∪ y)
  have a₂ := bound (B ∪ insert i y)
  unfold delta counts
  omega

def Detected (q k : Finset ι → ℕ) (Y : Finset ι) (d : ℕ) : Prop :=
  ∃ B D, B ∪ D ⊆ Y ∧ Disjoint B D ∧ D.card ≤ d ∧ error B D q k ≠ 0

/-- A common dependency is visible on a fair face of dimension bounded
by the projected degree and the number of ternary count digits needed. -/
theorem detected (p : Pivot f Y) (a : AffineProjection f S) (hs : Y ⊆ S)
    (hd : DegreeLE (projected f S) r) (bound : ∀ x, (cell f Y x).card ≤ 3^j)
    (c : Conflict ∅ Y q (counts f Y)) :
    Detected q (counts f Y) Y (2*j*r) := by
  obtain ⟨B,D,sub,dis,h,t⟩ := c.minimal (Y := Y) (by simp) (by simp)
  obtain ⟨i,x,y,u,b⟩ := t.witness h
  exact ⟨B,D,sub,dis,b.size p a hs hd sub bound,t.nonzero h⟩

theorem stable_test (p : Pivot f Y) (t : Below (weight f) Y.card r)
    (large : 2^r ≤ 3^j) (c : Conflict ∅ Y q (counts f Y)) :
    Detected q (counts f Y) Y (2*j*r) := by
  obtain ⟨S,hs,sz,a,hd⟩ := p.stability t
  exact detected p a hs hd (fun x => (p.cell_stability t x).trans large) c

theorem endpoint_test (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card)
    (c : Conflict ∅ Y q (counts f Y)) : Detected q (counts f Y) Y 4 := by
  obtain ⟨S,hs,sz,a⟩ := p.plus_two t
  have d := ((p.lower.projected_cost S).mono (show S.card - Y.card ≤ 2 by omega)).degree
  exact detected (j := 1) p a hs d (p.at_most_three t) c

theorem thin_test (p : Pivot f Y) (t : Thin f Y)
    (c : Conflict ∅ Y q (counts f Y)) : Detected q (counts f Y) Y 2 := by
  have h : Below (weight f) Y.card 1 := by unfold Below; unfold Thin at t; omega
  exact stable_test (j := 1) p h (by decide) c

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
