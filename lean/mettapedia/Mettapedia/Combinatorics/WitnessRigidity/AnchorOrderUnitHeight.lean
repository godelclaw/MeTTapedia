import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDelay

/-!
# Sharp test length for unit costs on every alphabet with at least three letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

variable {G : Paths} {l x y u w V Z H L : ℕ}

theorem sufficient (hn : 0 < H) : Sufficient n H (cutoff n H) := by
  intro X _ R T c p he ht hc hp hi
  rw [← he]
  exact horizon hc hp hi ht hn

theorem lower {b : ℕ} (hx : 2 ≤ x) (hb : 2 ≤ b) (hj : l < b)
    (hn : x+b = n+1) (hu : 0 < u) (hw : 0 < w) (hc : u.Coprime w)
    (ha : u ≤ (l+x)*H) (hd : w ≤ b*H) (ht : u+w ≤ (x+(b-l))*H)
    (he : (l+x)*w+b*u = L) : Necessary n H L := by
  let G : Paths := ⟨l,x,b,hx,hb,hj⟩
  have hh : G.sites = n := by change x+b-1 = n; omega
  rw [← he,← hh]
  exact delay G hu hw hc ha hd ht

theorem unit_height (hn : 3 ≤ n) : Optimal n 1 (cutoff n 1) := by
  let t := (n+1)/2
  let s := (n+2)/2
  have ht : 2 ≤ t := by unfold t; omega
  have hs : t ≤ s := by unfold t s; omega
  have hi : s ≤ t+1 := by unfold t s; omega
  have he : t+s = n+1 := by unfold t s; omega
  refine ⟨lower ht (ht.trans hs) (l := t-1) (by omega) he
    (by decide : 0 < 1) (by omega : 0 < s) (Nat.coprime_one_left _) ?_ ?_ ?_ ?_,
    sufficient (by decide)⟩
  · simp only [mul_one]; omega
  · simp
  · simp only [mul_one]; omega
  rw [cutoff,← he,mul_one,mul_one,add_mul,Nat.sub_mul,one_mul]
  have h : (t+s)^2/2 = t*s+t*s := by
    rcases (show s = t ∨ s = t+1 by omega) with hh|hh <;>
      rw [hh] <;> ring_nf <;> omega
  rw [h]
  have := Nat.le_mul_of_pos_left s (by omega : 0 < t)
  omega

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
