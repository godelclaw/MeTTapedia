import Mettapedia.Combinatorics.WitnessRigidity.NibbleUniform

/-!
# A common parity protects a center from every possible marking
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable {G : Finset (Finset V)} {r : ℕ}


variable [Fintype V]

theorem Apart.quarter (hg : Apart G) (hr : ∀ T ∈ G, T.card = r)
    (hp : 0 < r) (hv : ∀ T ∈ G, v ∉ T) :
    mean (fair (Color G)) (fun x => hit (phase x ≠ 0 ∧ v ∈ silent x)) = 1/4 := by
  obtain ⟨z,hz,he⟩ := hg.phase_flip hv fun T ht => card_pos.mp (by rw [hr T ht]; exact hp)
  have hh : mean (fair (Color G)) (fun x => hit (phase x ≠ 0 ∧ v ∈ silent x)) =
      survive (fair (Color G)) silent {v} / 2 := by
    apply fair_half (Equiv.addRight z)
    intro x
    change hit (phase x ≠ 0 ∧ v ∈ silent x) + hit (phase (x+z) ≠ 0 ∧ v ∈ silent (x+z)) = _
    rw [phase_add,hz,singleton_subset_iff,silent_mem,silent_mem,label_add,he,add_zero]
    have hx := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (phase x)
    rcases hx with hx|hx <;> simp [hx,show (1:Bit)+1 = 0 by decide,hit]
  rw [hh,hg.marginal hr (by simp; omega)]
  norm_num

variable [Fintype E]

def links (H : E → Finset V) (v : V) :=
  (star H v).image (fun e => (H e).erase v)

omit [Fintype V] in
theorem links_mem : S ∈ links H v ↔ ∃ e, v ∈ H e ∧ (H e).erase v = S := by simp [links]

omit [Fintype V] in
theorem links_avoid (H : E → Finset V) (v : V) : ∀ T ∈ links H v, v ∉ T := by
  intro T ht
  obtain ⟨e,_,rfl⟩ := links_mem.mp ht
  exact notMem_erase _ _

omit [Fintype V] in
theorem Regular.link_width (g : Regular H k D δ) (v : V) :
    ∀ T ∈ links H v, T.card = k-1 := by
  intro T ht
  obtain ⟨e,hv,rfl⟩ := links_mem.mp ht
  rw [card_erase_of_mem hv,g.width]

theorem protected_center {x : Color (links H v)} (hp : phase x ≠ 0) (hv : v ∈ silent x)
    (u : E → Bool) : v ∈ rest H (silent x) u := by
  apply mem_sdiff.mpr
  refine ⟨hv,fun hh => ?_⟩
  obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hh
  have hL := (offered_mem.mp he).1
  have he' : (H e).erase v ∈ links H v := links_mem.mpr ⟨e,hv',rfl⟩
  apply hp
  exact (x.property _ he').symm.trans (sum_eq_zero fun i hi =>
    silent_mem.mp (hL (mem_of_mem_erase hi)))

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
