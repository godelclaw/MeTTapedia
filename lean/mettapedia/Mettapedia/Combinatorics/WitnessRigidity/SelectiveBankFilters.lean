import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankNames

/-!
# One fixed list isolating every nonempty subset of the witness universe
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

variable {b : Bank (Arc G) m h} {e : Names G m h ↪ W}

abbrev Index (W : Type*) (m : ℕ) := Fin (width m) ⊕ W

def filters (e : Names G m h ↪ W) : Index W m → Finset W
  | .inl i => insert (e none) (univ.image (fun j => e (some (.inr (i,j)))))
  | .inr w => ({w} : Finset W).erase (e none)

@[simp] theorem positive (i : Fin (width m)) : e none ∈ filters e (.inl i) := by
  simp [filters]

@[simp] theorem negative (w : W) : e none ∉ filters e (.inr w) := by
  simp [filters]

theorem valid {X : Type*} (hm : 14 ≤ m)
    (e : Names G m h ↪ W) (R : X → W → Prop) : Valid R (filters e) := by
  intro x hx
  by_cases hn : ∃ w, R x w ∧ w ≠ e none
  · obtain ⟨w,hw,he⟩ := hn
    exact ⟨.inr w,w,⟨hw,mem_erase.mpr ⟨he,mem_singleton_self _⟩⟩,
      fun _ hy => mem_singleton.mp (mem_erase.mp hy.2).2⟩
  have he (z) (hz : R x z) : z = e none := Classical.byContradiction fun h => hn ⟨z,hz,h⟩
  obtain ⟨z,hz⟩ := hx
  exact ⟨.inl ⟨0,width_pos hm⟩,e none,⟨he z hz ▸ hz,positive _⟩,
    fun _ hy => he _ hy.1⟩

theorem single (a : Arc G) :
    Success (holds b e x) (filters e) (.inr (e (some (.inl a)))) ↔ a ∈ events G x := by
  rw [← arc_active (b := b),← named (e := e)]
  have he : e (some (.inl a)) ≠ e none := by simp
  constructor
  · rintro ⟨w,⟨hw,hf⟩,_⟩
    rwa [← show w = e (some (.inl a)) from mem_singleton.mp (mem_erase.mp hf).2]
  · exact fun hz => ⟨_,⟨hz,mem_erase.mpr ⟨he,mem_singleton_self _⟩⟩,
      fun _ hy => mem_singleton.mp (mem_erase.mp hy.2).2⟩

theorem fallback (i : Fin (width m)) :
    Success (holds b e x) (filters e) (.inl i) ↔ b i ∉ rejects m h (events G x) := by
  rw [shared_success (show holds b e x (e none) from Or.inl rfl) (positive i),mem_rejects]
  apply not_congr
  constructor
  · rintro ⟨w,hw,he,ha⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp hw).resolve_left he)
    exact ⟨j,(tuple_active i j).mp ((named _).mp ha)⟩
  rintro ⟨j,hj⟩
  exact ⟨_,mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩),
    by simp,(named _).mpr ((tuple_active i j).mpr hj)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
