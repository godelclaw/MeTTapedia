import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceRigid

/-!
# What two different partitions let an adaptive procedure observe
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {x y : I → Bool} {s t : Finset I} {w : Finset I → ℝ}

def Incompatible (f : (I → Bool) → Bool) (s t : Finset I) :=
  ∀ x, Face f x s → ¬ Face f x t

omit [DecidableEq I] in
theorem incompatible (hp : Alternates p) (h : Extremal p f d)
    (hs : s.card = d) (ht : t.card = d) {i : I} (hi : i ∈ s) (hj : i ∈ t) (hn : s ≠ t) :
    Incompatible f s t := by
  intro z hz hw
  by_cases he : p z = f z
  · exact hn ((h.unique he hs hz).trans (h.unique he ht hw).symm)
  have he' := error_neighbor hp h.isolated he i
  exact hn ((h.unique he' hs (hz.move hi)).trans (h.unique he' ht (hw.move hj)).symm)

theorem split (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) (hr : ¬ Rigid p f d) :
    ∃ s t : Finset I, s.Nonempty ∧ t.Nonempty ∧
      (∃ x, Face f x s) ∧ (∃ y, Face f y t) ∧ Incompatible f s t := by
  have hh : ∃ x y, p x ≠ f x ∧ p y ≠ f y ∧ ¬ choices f d x ⊆ choices f d y := by
    by_contra! hh
    exact hr (fun x y hx hy => Subset.antisymm (hh x y hx hy) (hh y x hy hx))
  obtain ⟨x,y,hx,hy,hxy⟩ := hh
  obtain ⟨s,hs,hn⟩ := not_subset.mp hxy
  have ha := choice_iff.mp hs
  obtain ⟨i,hi⟩ := card_pos.mp (ha.1.trans_gt hd)
  have hemi : i ∈ (choices f d y).biUnion id := by rw [cover hp h hc hy]; exact mem_univ _
  obtain ⟨t,ht,hj⟩ := mem_biUnion.mp hemi
  have hb := choice_iff.mp ht
  exact ⟨s,t,⟨i,hi⟩,⟨i,hj⟩,⟨x,ha.2⟩,⟨y,hb.2⟩,
    incompatible hp h ha.1 hb.1 hi hj (fun he => hn (he.symm ▸ ht))⟩

omit [Fintype I] [DecidableEq I] in
theorem separate (h : Incompatible f s t) (hx : Face f x s) (hy : Face f y t)
    (he : ∀ i, i ∉ s → i ∉ t → x i = y i) : False := by
  let z := fun i => if i ∈ s then y i else x i
  apply h z (hx.recenter (by intro i hi; simp [z,hi]))
  apply hy.recenter
  intro i hi
  by_cases hs : i ∈ s
  · simp [z,hs]
  simp [z,hs,he i hs hi]

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
