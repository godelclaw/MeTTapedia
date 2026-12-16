import Mettapedia.Combinatorics.WitnessRigidity.Opposite
import Mettapedia.Combinatorics.WitnessRigidity.Gather

/-!
# Reconstruction at minimum with one column omitted

The empty assignment is supplied. Therefore all affine offsets vanish.
Knowing the slopes of all but one output coordinate fixes those outputs.
The parity of each extension supplies the last bit for free.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}
variable {f : Finset ι → F} {z : Finset ι}
variable {g : Finset ι → F}

namespace Hidden

theorem Minimum.mass (h : Minimum Y f) : face (twist f) Y ∅ = 1 := by
  have ht := h.top
  rw [coefficient_eq] at ht
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (ht.trans (mul_one _).symm)

theorem Minimum.parity (h : Minimum Y f) (hx : f x ≠ 0) :
    (-1:F)^x.card = (-1:F)^(x ∩ Y).card := by
  have hc : cell (twist f) Y (x ∩ Y) = {x} := by
    ext z
    rw [mem_cell,twist_ne,mem_singleton]
    exact ⟨fun hz => h.unique hz.1 hx hz.2,by rintro rfl; exact ⟨hx,rfl⟩⟩
  have hs := h.pivot.mass_eq (inter_subset_right (s₁ := x))
  rwa [face_eq_sum,hc,sum_singleton,h.mass,mul_one,twist,(h.boolean _).resolve_left hx,mul_one] at hs

theorem Minimum.bit_formula (h : Minimum Y f) (hx : f x ≠ 0) (j : ι) :
    bit F j x = ∑ a ∈ x ∩ Y, entry (twist f) (Y.erase a) j := by
  have hp := fixed_prediction (h.free j) (mem_cell.mpr ⟨(twist_ne ..).mpr hx,rfl⟩)
  have he := fixed_prediction (h.free j) (mem_cell.mpr
    ⟨(twist_ne f ∅).mpr (by rw [h.seed]; decide),rfl⟩)
  rw [h.pivot.predict_formula,empty_inter,sum_empty,add_zero] at he
  rw [hp,h.pivot.predict_formula,← he,bit,ite_eq_right (notMem_empty _),zero_add]
  exact sum_congr rfl fun a ha => by
    rw [gradient,ite_eq_left (mem_inter.mp ha).2,h.mass,div_one]

omit [Fintype ι] in
theorem last_bit (u : ι) (h : ∀ j, j ≠ u → bit F j x = bit F j z)
    (he : (-1:F)^x.card = (-1:F)^z.card) : x = z := by
  have hs : x.erase u = z.erase u := by
    apply ext_bit (K := F)
    intro j
    by_cases hj : j = u
    · simp [bit,hj]
    · simpa [bit,hj] using h j hj
  have hn : ∀ A B : Finset ι, u ∈ A → u ∉ B → A.erase u = B.erase u →
      (-1:F)^A.card = (-1:F)^B.card → False := by
    intro A B ha hb e t
    rw [erase_eq_of_notMem hb] at e
    rw [← card_erase_add_one ha,e,pow_succ] at t
    exact (by decide : (-1:F) ≠ 1)
      (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (t.trans (mul_one _).symm))
  by_cases hx : u ∈ x <;> by_cases hz : u ∈ z
  · rw [← insert_erase hx,← insert_erase hz,hs]
  · exact (hn _ _ hx hz hs he).elim
  · exact (hn _ _ hz hx hs.symm he.symm).elim
  · rwa [erase_eq_of_notMem hx,erase_eq_of_notMem hz] at hs

def scan (Y : Finset ι) (u : ι) :=
  (Y ×ˢ Yᶜ.erase u).image fun t => exchange Y t.1 t.2

theorem scan_bound (hu : u ∉ Y) : (scan Y u).card ≤ Y.card * (Yᶜ.card - 1) := by
  unfold scan
  apply card_image_le.trans
  rw [card_product,card_erase_of_mem (mem_compl.mpr hu)]

theorem matched (hf : Minimum Y f) (hg : Minimum Y g)
    (hs : ∀ S ∈ scan Y u, leading Y f S = leading Y g S)
    (hx : f x ≠ 0) (hz : g z ≠ 0) (he : x ∩ Y = z ∩ Y) : x = z := by
  apply last_bit u _ ((hf.parity hx).trans ((congrArg (fun y : Finset ι => (-1:F)^y.card)
    he).trans (hg.parity hz).symm))
  intro j hj
  by_cases h : j ∈ Y
  · have e := congrArg (fun y => bit F j y) he
    simpa [bit,h] using e
  rw [hf.bit_formula hx,hg.bit_formula hz,he]
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_inter.mp ha).2
  have hh : exchange Y a j ∈ scan Y u := mem_image.mpr
    ⟨(a,j),mem_product.mpr ⟨ha',mem_erase.mpr ⟨hj,mem_compl.mpr h⟩⟩,rfl⟩
  have hc : (exchange Y a j).card = Y.card := by
    rw [exchange,card_insert_of_notMem (notMem_mono (erase_subset ..) h),card_erase_add_one ha']
  have e := hs _ hh
  rw [leading,leading,ite_eq_left hc,ite_eq_left hc,coefficient_eq,coefficient_eq] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e

theorem transfer_hit (hf : Minimum Y f) (hg : Minimum Y g)
    (hs : ∀ S ∈ scan Y u, leading Y f S = leading Y g S)
    (hx : f x ≠ 0) : g x ≠ 0 := by
  have he : x ∩ Y ∈ (models g).image (fun z => z ∩ Y) := by
    rw [hg.project]
    exact mem_powerset.mpr inter_subset_right
  obtain ⟨z,hz,he⟩ := mem_image.mp he
  have hv := (mem_filter.mp hz).2
  rwa [matched hf hg hs hx hv he.symm]

theorem scan_determines (hf : Minimum Y f) (hg : Minimum Y g)
    (hs : ∀ S ∈ scan Y u, leading Y f S = leading Y g S) : f = g := by
  funext x
  by_cases hx : f x ≠ 0
  · exact ((hf.boolean _).resolve_left hx).trans
      ((hg.boolean _).resolve_left (transfer_hit hf hg hs hx)).symm
  · have hz := mt (transfer_hit (x := x) hg hf (fun _ hS => (hs _ hS).symm)) hx
    rw [not_not.mp hx,not_not.mp hz]

theorem leading_queries_iff (hu : u ∉ Y) :
    (∃ t : QueryTree (Finset ι) F (Finset ι → F) k,
      ∀ f, Minimum Y f → t.run (leading Y f) = f) ↔
      Y.card * (Yᶜ.card - 1) ≤ k := by
  constructor
  · rintro ⟨t,h⟩
    exact leading_lower_bound Y t id h
  · intro hk
    exact QueryTree.determine (Minimum Y) (leading Y) (scan Y u) ((scan_bound hu).trans hk)
      (fun _ _ => scan_determines)

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
