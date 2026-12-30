import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneLines

/-!
# A regular multihypergraph on the lines of the partial plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

variable [NeZero s]


theorem pt_card (s : ℕ) [NeZero s] : Fintype.card (Pt s) = s^2 := by
  simp [Pt,ZMod.card,sq]

theorem line_card (s d : ℕ) [NeZero s] : Fintype.card (Line s d) = d*s := by
  simp [Line,ZMod.card]

theorem full_star (a : Line s d) : star (trace d) a = univ.image (along a) := by
  ext x
  rw [Nibble.star_mem,mem_image]
  constructor
  · exact fun h => ⟨_,mem_univ _,along_eq h⟩
  rintro ⟨t,_,rfl⟩
  exact along_mem ..

theorem line_length (a : Line s d) : (star (trace d) a).card = s := by
  rw [full_star,card_image_of_injective _ (along_inj a),card_univ,ZMod.card]

omit [NeZero s] in
theorem pair_small [Fintype E] {H : E → Finset V}
    (hu : ∀ x y, v ∈ H x → u ∈ H x → v ∈ H y → u ∈ H y → x = y) :
    ((star H v ∩ star H u).card:ℝ) ≤ 1 := by
  have hh : (star H v ∩ star H u).card ≤ 1 := by
    refine card_le_one.mpr (fun x hx y hy => ?_)
    exact hu x y (Nibble.star_mem.mp (mem_inter.mp hx).1) (Nibble.star_mem.mp (mem_inter.mp hx).2)
      (Nibble.star_mem.mp (mem_inter.mp hy).1) (Nibble.star_mem.mp (mem_inter.mp hy).2)
  exact_mod_cast hh

theorem Good.regular (g : Good s d) (hd : 0 < d) :
    Regular (trace (s := s) d) d s (1/s) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  refine ⟨hd,hs,by positivity,fun x => trace_card x _,fun a => ?_,fun a b hn => ?_⟩
  · rw [line_length]
  rw [div_mul_cancel₀ _ hs.ne']
  exact pair_small fun _ _ => g.unique hn

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
