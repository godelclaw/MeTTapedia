import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDyadic

/-!
# The maximum correction below a fixed combined parameter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Growth

open Sieve Filter Topology Real

def index (M : ℕ) :=
  ((Icc 2 M) ×ˢ (Icc 2 M)).filter fun a => 2*a.1*a.2 ≤ M

def peak (M : ℕ) := (index M).sup fun a => defect a.1 a.2

theorem member {i : ℕ × ℕ} : i ∈ index M ↔
    2 ≤ i.1 ∧ 2 ≤ i.2 ∧ 2*i.1*i.2 ≤ M := by
  simp only [index,mem_filter,mem_product,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  rintro ⟨ha,hb,hh⟩
  have := Nat.le_mul_of_pos_left i.2 (by omega : 0 < 2*i.1)
  have := Nat.le_mul_of_pos_right (2*i.1) (by omega : 0 < i.2)
  exact ⟨⟨⟨ha,by omega⟩,hb,by omega⟩,hh⟩

theorem le_peak (ht : 2 ≤ t) (hH : 2 ≤ H) (h : 2*t*H ≤ M) :
    defect t H ≤ peak M :=
  le_sup (f := fun a : ℕ × ℕ => defect a.1 a.2)
    (member (i := (t,H)) |>.mpr ⟨ht,hH,h⟩)

theorem mono : Monotone peak := by
  intro i j h
  apply Finset.sup_le
  intro a ha
  obtain ⟨ht,hh,hm⟩ := member.mp ha
  exact le_peak ht hh (hm.trans h)

theorem lower (hk : 128 ≤ k) (hm : k^(8*k) ≤ M) : k ≤ peak M := by
  obtain ⟨t,H,ht,hh,hc,he⟩ := small_example hk
  exact he ▸ le_peak (by omega : 2 ≤ t) hh (hc.trans hm)

theorem upper {D : ℕ} (hm : 0 < m) (hs : 8*m*(D+1) ≤ 2^m) :
    peak (2^D) ≤ width (16*m) * 2^m := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨ht,hh,hc⟩ := member.mp ha
  exact Sieve.size ht hh hc hm hs

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
