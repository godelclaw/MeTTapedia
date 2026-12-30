import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderForce

/-!
# Realizing two pairs of cycle totals with bounded integral charges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

variable {G : Paths} {l x y u w V Z H : ℕ}

theorem assign (hu : u ≤ (G.l+G.x)*H) (hw : w ≤ G.b*H)
    (ht : u+w ≤ (G.x+(G.b-G.l))*H) :
    ∃ v : G.Values H, v.fst = -(u:ℤ) ∧ v.snd = (w:ℤ) := by
  let s := max (-((G.l*H:ℕ):ℤ)) (max ((w:ℤ)-(((G.b-G.l)*H:ℕ):ℤ)) (-u-((G.x*H:ℕ):ℤ)))
  have hb : G.b*H = G.l*H + (G.b-G.l)*H := by
    rw [← add_mul,Nat.add_sub_of_le G.join.le]
  rw [add_mul] at hu ht
  rw [hb] at hw
  refine ⟨⟨-u,w,s,?_,?_,?_⟩,rfl,rfl⟩ <;> rw [abs_le,← Nat.cast_mul]
    <;> simp only [s,max_def] <;> split_ifs <;> omega

theorem bezout (hu : 0 < u) (hw : 0 < w) (hc : u.Coprime w) :
    ∃ V Z : ℕ, V < u ∧ 0 < Z ∧ Z ≤ w ∧ u*Z = w*V+1 := by
  by_cases he : w = 1
  · subst w
    exact ⟨u-1,1,by omega,by decide,le_rfl,by simp [Nat.sub_add_cancel hu]⟩
  obtain ⟨Z,hZ,hz⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  let V := u*Z/w
  have hh : u*Z = w*V+1 := by simpa [hz,V,add_comm] using (Nat.mod_add_div (u*Z) w).symm
  refine ⟨V,Z,?_,?_,hZ.le,hh⟩
  · by_contra! h
    have := Nat.mul_le_mul_left w h
    have := Nat.mul_lt_mul_of_pos_left hZ hu
    linarith
  by_contra! h
  rw [show Z = 0 by omega,mul_zero] at hh
  omega

theorem counts {a b : ℕ} (h : u*Z = w*V+1) (hs : b*w ≤ a*u) (ht : a*V < b*Z) :
    w ≤ a ∧ u ≤ b := by
  have hw := Nat.mul_le_mul_left w (show a*V+1 ≤ b*Z from ht)
  have hu := Nat.mul_le_mul_left u (show a*V+1 ≤ b*Z from ht)
  constructor
  · linarith [Nat.mul_le_mul_left Z hs,congrArg (· * a) h]
  linarith [Nat.mul_le_mul_left V hs,congrArg (· * b) h]

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
