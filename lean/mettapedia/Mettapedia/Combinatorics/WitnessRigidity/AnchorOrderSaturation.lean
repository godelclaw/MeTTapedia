import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderException

/-!
# Constructing nearly saturated paths from the common contribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

theorem saturated {l x b s : ℕ} (hH : 0 < H)
    (hx : 2 ≤ x) (hb : 2 ≤ b) (hj : l < b) (hn : x+b = n+1)
    (hu : 0 < u) (hw : 0 < w) (hc : u.Coprime w)
    (hs : s ≤ l*H) (hp : l*H < s+H)
    (ha : u+s = x*H) (hd : w = (b-l)*H+s)
    (he : L = (l+x)*w+b*u) (hl : 2*(l+x) < L) :
    Example n H L := by
  let G : Paths := ⟨l,x,b,hx,hb,hj⟩
  have h₁ : |(s:ℤ)| ≤ (l:ℤ)*H := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs
  have h₂ : |-(u:ℤ)-s| = (x:ℤ)*H := by
    rw [sub_eq_add_neg,← neg_add,abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast ha
  have h₃ : |(w:ℤ)-s| = ((b-l:ℕ):ℤ)*H := by
    rw [hd,Nat.cast_add,add_sub_cancel_right,abs_of_nonneg (by positivity),Nat.cast_mul]
  let v : G.Values H := ⟨-(u:ℤ),w,s,h₁,h₂.le,h₃.le⟩
  have hh : Ends v := by
    refine ⟨hH,h₃,?_,?_,Or.inl h₂⟩
    · change (x:ℤ)*H < |-(u:ℤ)-s|+H
      rw [h₂]
      omega
    change (l:ℤ)*H < |(s:ℤ)|+H
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hp
  exact ⟨G,v,u,w,by change x+b-1 = n; omega,⟨hH,hu,hw,hc,rfl,rfl,he⟩,hl,hh.near⟩

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
