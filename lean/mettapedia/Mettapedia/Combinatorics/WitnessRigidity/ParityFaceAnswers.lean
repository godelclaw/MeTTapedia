import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceCover

/-!
# Any one omitted bit, a whole optimal mask, and the verdict
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem mask_safe (hd : 0 < d) : Transfers (Witness f d) (Safe f) := by
  rintro x s ⟨t,ht⟩
  have he := (ht x (by simp)).1
  obtain ⟨i,hi⟩ := card_pos.mp (he.trans_gt hd)
  exact ⟨i,fun y hy => (ht y hy).2.safe hi⟩

omit [Fintype I] [DecidableEq I] in
theorem Face.recenter {x y : I → Bool} {s : Finset I} (h : Face f x s)
    (hy : ∀ i ∉ s, x i = y i) : Face f y s :=
  fun _ hz => (h _ hy).symm.trans (h _ (fun i hi => (hy i hi).trans (hz i hi)))

omit [DecidableEq I] in
theorem extend (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    {x : I → Bool} {s : Finset I} (hs : Face f x s) :
    ∃ t, s ⊆ t ∧ Witness f d x t := by
  have step (z : I → Bool) (hz : p z = f z) (hh : Face f z s) :
      ∃ t, s ⊆ t ∧ Witness f d z t := by
    obtain ⟨t,ht,he⟩ := hc z
    exact ⟨t,by rw [h.unique hz ht he]; exact hh.subset,ht,he⟩
  by_cases hx : p x = f x
  · exact step x hx hs
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · obtain ⟨t,ht,he⟩ := hc x
    exact ⟨t,empty_subset _,ht,he⟩
  obtain ⟨t,ht,hh⟩ := step _ (error_neighbor hp h.isolated hx i) (hs.move hi)
  exact ⟨t,ht,hh.1,by simpa using hh.2.move (ht hi)⟩

theorem mask (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d) :
    Transfers (Value f) (Witness f d) := by
  intro x s hs
  obtain ⟨t,ht,hh⟩ := extend hp h hc (s := sᶜ) (x := x)
    (face_iff.mpr (by simpa using hs))
  exact ⟨t,fun y hy => ⟨hh.1,hh.2.recenter (fun i hi =>
    hy i (by by_contra hn; exact hi (ht (mem_compl.mpr hn))))⟩⟩

theorem three_tasks (hp : Alternates p) (h : Extremal p f d)
    (hc : Faced f d) (hd : 0 < d) :
    Transfers (Safe f) (Value f) ∧ Transfers (Value f) (Witness f d) ∧
      Transfers (Witness f d) (Safe f) :=
  ⟨square_iff.mp (h.isolated.square hp),mask hp h hc,mask_safe hd⟩

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
