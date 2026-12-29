import Mettapedia.Combinatorics.PolymerGas.CoverReserve

/-!
# Counting annular pairs across many geometric scales

At each scale locate points near a fixed finite set. A point with a
second such point in a prescribed annulus can be charged to an increase
in the packing number. Summing the charges costs only a bounded multiple
of the size of the fixed set, even on a periodic box.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d : ℕ} {n : Fin d → ℕ} {S T : Finset (Torus n)} {r s : ℕ}

/-- Extend a large-scale packing by points in the small-scale holes. -/
theorem fill_packing (hr : r ≤ s) (S : Finset (Torus n)) :
    ∃ Y ⊆ S, ∃ Z ⊆ S, Apart s Y ∧ packing s S + Z.card ≤ packing r S ∧
      ∀ x ∈ S, ∃ y ∈ Y ∪ Z, x ∈ box r y := by
  obtain ⟨Y,hy,ay,cy⟩ := packed s S
  obtain ⟨Z,hz,az,hnet⟩ := maximal_net r (outside r S Y)
  have hz' : Z ⊆ S := hz.trans (outside_subset _ _)
  have hsep (z) (h : z ∈ Z) := (mem_outside.mp (hz h)).2
  have hd : Disjoint Y Z := disjoint_left.mpr fun x hx hx' =>
    hsep x hx' x hx (center _ _)
  have ha : Apart r (Y ∪ Z) := by
    intro x hxi y hyi hxy
    rcases mem_union.mp hxi with hi|hi <;> rcases mem_union.mp hyi with hj|hj
    · exact ay x hi y hj (mono hr _ hxy)
    · exact (hsep y hj x hi hxy).elim
    · exact (hsep x hi y hj (symm hxy)).elim
    · exact az x hi y hj hxy
  have hc := ha.le (union_subset hy hz')
  rw [card_union_of_disjoint hd,cy] at hc
  refine ⟨Y,hy,Z,hz',ay,hc,?_⟩
  intro x hx
  by_cases h : ∃ y ∈ Y, x ∈ box r y
  · obtain ⟨y,hy,hxy⟩ := h
    exact ⟨y,mem_union_left _ hy,hxy⟩
  push Not at h
  obtain ⟨z,hz,hxz⟩ := hnet x (mem_outside.mpr ⟨hx,h⟩)
  exact ⟨z,mem_union_right _ hz,hxz⟩

/-- All recorded pairs at a scale share the same small set of centers.
The two ends may come from different lists. -/
theorem annulus_charge (S : Finset (Torus n)) {p q : ℕ}
    (hr : r ≤ s) (hs : p+r+q+(p+r) ≤ s) :
    ∃ Z ⊆ S, packing s S + Z.card ≤ packing r S ∧
      ∀ x ∈ S.biUnion (box p), ∀ y ∈ S.biUnion (box p),
        y ∈ box q x → y ∉ box (p+r+(p+r)) x →
          x ∈ Z.biUnion (box (p+r+q)) := by
  obtain ⟨Y,_,Z,hz,ha,hc,hn⟩ := fill_packing hr S
  refine ⟨Z,hz,hc,?_⟩
  have cover (x) (hx : x ∈ S.biUnion (box p)) :
      ∃ y ∈ Y ∪ Z, x ∈ box (p+r) y := by
    obtain ⟨u,hu,hux⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,hyu⟩ := hn u hu
    exact ⟨y,hy,symm (add (symm hux) (symm hyu))⟩
  intro x hx y hy hxy hf
  obtain ⟨u,hu,hux⟩ := cover x hx
  obtain ⟨v,hv,hvy⟩ := cover y hy
  rcases mem_union.mp hu with hu|hu
  · rcases mem_union.mp hv with hv|hv
    · have h := ha u hu v hv (mono hs _ (add (add hux hxy) (symm hvy)))
      subst v
      exact (hf (add (symm hux) hvy)).elim
    · exact mem_biUnion.mpr ⟨v,hv,add hvy (symm hxy)⟩
  · exact mem_biUnion.mpr ⟨u,hu,mono (by omega) _ hux⟩

private theorem telescope_counts (m h M : ℕ) (u w : ℕ → ℕ)
    (hu : ∀ i, u i ≤ M) (hw : ∀ i, w i + u (i+h) ≤ u i) :
    ∑ i ∈ range m, w i ≤ h*M := by
  have hh := sum_le_sum (s := range m) (fun i _ => hw i)
  rw [sum_add_distrib] at hh
  have hg := sum_range_add u h m
  simp only [Nat.add_comm h] at hg
  rw [sum_range_add u m h] at hg
  have he : ∑ i ∈ range h, u i ≤ h*M := by
    refine (sum_le_sum fun i _ => hu i).trans ?_
    simp
  omega

/-- The factor h is a number of scales, and M is the maximum number
of recorded positions in one enlarged ball at its own scale. -/
theorem annulus_total (S : Finset (Torus n)) (X : ℕ → Finset (Torus n))
    {b p q h M : ℕ} (m : ℕ) (hb : 1 ≤ b) (hs : 2*(p+1)+q ≤ b^h)
    (hw : ∀ i, ∀ x ∈ X i, x ∈ S.biUnion (box (p*b^i)) ∧
      ∃ y ∈ S.biUnion (box (p*b^i)), y ∈ box (q*b^i) x ∧
        y ∉ box (2*(p+1)*b^i) x)
    (hc : ∀ i, ∀ z ∈ S, (X i ∩ box ((p+1+q)*b^i) z).card ≤ M) :
    ∑ i ∈ range m, (X i).card ≤ h * (S.card * M) := by
  refine telescope_counts m h (S.card * M) (fun i => packing (b^i) S * M)
    (fun i => (X i).card) (fun i => Nat.mul_le_mul_right M (packing_le _ _)) ?_
  intro i
  have hd : p*b^i + b^i + q*b^i + (p*b^i + b^i) ≤ b^(i+h) := by
    rw [add_comm i h,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right (b^i) hs)
    exact le_of_eq (by ring)
  obtain ⟨Z,hz,hk,hz'⟩ := annulus_charge S
    (Nat.pow_le_pow_right hb (Nat.le_add_right i h)) hd
  let F := fun z => X i ∩ box ((p+1+q)*b^i) z
  have ht : X i ⊆ Z.biUnion F := by
    intro x hx
    obtain ⟨hu,y,hy,hy',hne⟩ := hw i x hx
    rw [show 2*(p+1)*b^i = p*b^i + b^i + (p*b^i + b^i) by ring] at hne
    obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp (hz' x hu y hy hy' hne)
    rw [show p*b^i + b^i + q*b^i = (p+1+q)*b^i by ring] at hxz
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hx,hxz⟩⟩
  have hsize := (card_le_card ht).trans (card_biUnion_le_card_mul Z F M
    (fun z hz' => hc i z (hz hz')))
  have he := Nat.mul_le_mul_right M hk
  rw [add_mul] at he
  omega

end Mettapedia.Combinatorics.PolymerGas.CoverBox
