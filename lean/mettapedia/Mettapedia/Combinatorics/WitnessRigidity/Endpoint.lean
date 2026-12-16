import Mettapedia.Combinatorics.WitnessRigidity.Projected
import Mettapedia.Combinatorics.WitnessRigidity.PlusTwo

/-!
# Order and support through an affine projection

A projection admitting affine recovery preserves the vanishing order
in both directions. On the original coordinates, the support has a
description by affine equations and one inequation whose degree is
bounded by the excess of the projection size over the order.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

variable {S : Finset ι} {m d : ℕ}

theorem AffineProjection.inverse (a : AffineProjection f S) :
    ∃ q, AffineOnSupport (face f S) q ∧ (∀ x, f x ≠ 0 → q (x ∩ S) = x) ∧
      transfer q (face f S) = f := by
  classical
  let r (x : Finset ι) := x ∩ S
  let q (z : Finset ι) := if h : ∃ x, f x ≠ 0 ∧ r x = z then h.choose else ∅
  have inv (x) (hx : f x ≠ 0) : q (r x) = x := by
    have H : ∃ u, f u ≠ 0 ∧ r u = r x := ⟨x,hx,rfl⟩
    rw [show q (r x) = H.choose from dite_eq_left H]
    exact a.injective H.choose_spec.1 hx H.choose_spec.2
  refine ⟨q,?_,inv,transfer_inverse (q := r) inv⟩
  intro j
  obtain ⟨L,hL,h⟩ := a j
  refine ⟨L,hL,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (transfer_ne a.injective z).mp hz
  exact (congrArg (bit K j) (inv x hx)).trans (h x hx).symm

theorem AffineProjection.order_iff (a : AffineProjection f S) :
    Vanishes f m ↔ Vanishes (face f S) m := by
  refine ⟨fun h => h.project _,?_⟩
  intro h
  obtain ⟨q,hq,_,e⟩ := a.inverse
  exact e ▸ h.transfer_on hq

theorem AffineProjection.degree_iff (a : AffineProjection f S) (hs : m ≤ S.card) :
    Vanishes f m ↔ DegreeLE (projected f S) (S.card-m) := by
  refine ⟨fun h => (h.projected_cost _).degree,?_⟩
  intro h
  apply a.order_iff.mpr
  rw [face_projected]
  have e : alternatingOn S (projected f S) = fun x =>
      (if x ⊆ S then (-1:K)^x.card else 0) * projected f S x := by
    funext x; simp [alternatingOn,ite_mul]
  rw [e]
  exact (h.cost _ _ (parity_on K S)).mono (by omega)

theorem AffineProjection.extension (a : AffineProjection f S) (x : Finset ι) :
    projected f S x ≠ 0 ↔ ∃ z, f z ≠ 0 ∧ z ∩ S = x ∩ S := by
  rw [projected,signed,mul_ne_zero_iff,and_iff_right (by simp)]
  exact transfer_ne a.injective _

theorem AffineProjection.equations (a : AffineProjection f S) :
    ∃ E : ι → Finset ι → K, (∀ i, LinearForm (E i)) ∧
      ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ projected f S x ≠ 0 := by
  have hx := a.extension
  choose L hl he using a
  refine ⟨fun i x => bit K i x - L i (x ∩ S),
    fun i => (LinearForm.bit K i).sub ((hl i).limit S),?_⟩
  intro x
  rw [hx]
  constructor
  · intro hx
    exact ⟨fun i => sub_eq_zero.mpr (he i x hx).symm,x,hx,rfl⟩
  rintro ⟨hx,z,hz,e⟩
  have eq : x = z := by
    apply ext_bit (K := K)
    intro i
    exact (sub_eq_zero.mp (hx i)).trans ((congrArg (L i) e.symm).trans (he i z hz))
  exact eq.symm ▸ hz

theorem AffineProjection.cell_bound [DecidableEq K] (a : AffineProjection f S)
    (hs : Y ⊆ S) (y : Finset ι) : (cell f Y y).card ≤ 2^(S.card - Y.card) := by
  rw [← card_sdiff_of_subset hs,← card_powerset]
  apply card_le_card_of_injOn (fun x => x ∩ (S \ Y))
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  intro x hx z hz e
  apply a.injective (mem_cell.mp hx).1 (mem_cell.mp hz).1
  dsimp only at e ⊢
  have he := (mem_cell.mp hx).2.trans (mem_cell.mp hz).2.symm
  rw [← sdiff_union_of_subset hs,inter_union_distrib_left,inter_union_distrib_left,e,he]

/-- Every pivot fibre has at most four extensions, at the endpoint as well. -/
theorem Pivot.at_most_four {f : Finset ι → F} (p : Pivot f Y)
    (t : 2 * weight f ≤ 3 * 2^Y.card) (y : Finset ι) : (cell f Y y).card ≤ 4 := by
  obtain ⟨S,hs,hc,a⟩ := p.plus_two t
  exact (a.cell_bound hs y).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card - Y.card ≤ 2 by omega))

theorem Vanishes.endpoint_iff {f : Finset ι → F} (hw : 0 < weight f)
    (t : 2 * weight f ≤ 3 * 2^m) :
    Vanishes f m ↔ ∃ S, m ≤ S.card ∧ S.card ≤ m+2 ∧ AffineProjection f S ∧
      DegreeLE (projected f S) (S.card-m) := by
  constructor
  · intro h
    obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp hw)
    have hy : Y.card = m := by
      have := p.le h
      by_contra hn
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
      rw [pow_succ] at he
      have := p.minimum
      omega
    obtain ⟨S,hs,hc,a⟩ := p.plus_two (by rwa [hy])
    exact ⟨S,hy ▸ card_le_card hs,by omega,a,(h.projected_cost _).degree⟩
  rintro ⟨S,hs,_,a,g⟩
  exact (a.degree_iff hs).mpr g

theorem DegreeLE.endpoint {f : Finset ι → F} (h : DegreeLE f d)
    (hn : Fintype.card ι = d+m) (hw : 0 < weight f) (t : 2 * weight f ≤ 3 * 2^m) :
    ∃ (E : ι → Finset ι → F) (g : Finset ι → F), (∀ i, LinearForm (E i)) ∧
      DegreeLE g 2 ∧ ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x ≠ 0 := by
  have v : Vanishes (twist f) m := by
    simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
  obtain ⟨S,_,hc,a,hg⟩ := (Vanishes.endpoint_iff
    (by rwa [weight_twist]) (by rwa [weight_twist])).mp v
  obtain ⟨E,he,e⟩ := a.equations
  exact ⟨E,_,he,(hg.cost.mono (show S.card-m ≤ 2 by omega)).degree,
    fun x => (twist_ne f x).symm.trans (e x)⟩

end Mettapedia.Combinatorics.WitnessRigidity
