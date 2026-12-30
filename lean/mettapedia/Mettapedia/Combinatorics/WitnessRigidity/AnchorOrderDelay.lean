import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPricePair

/-!
# Necessary tests from bounded integer prices on two return paths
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

theorem late {v p : G.Values H}
    (hv : v.fst = -(u:ℤ)) (hw : v.snd = (w:ℤ))
    (hV : p.fst = -(V:ℤ)) (hZ : p.snd = (Z:ℤ)) (h : u*Z = w*V+1)
    (hf : Fails G.graph v.cost p.cost n) : (G.l+G.x)*w + G.b*u ≤ n := by
  obtain ⟨x,y,hb,⟨hg,hs⟩,ht⟩ := hf
  let a := G.visits x y G.first
  let b := G.visits x y G.second
  rw [v.total hb,hv,hw,Int.cast_neg,Int.cast_natCast,Int.cast_natCast] at hs
  rw [p.total hb,hV,hZ,Int.cast_neg,Int.cast_natCast,Int.cast_natCast] at ht
  have ha : b*w ≤ a*u := by
    exact_mod_cast (show (b:ℝ)*w ≤ a*(u:ℝ) by unfold a b; linarith)
  have hc : a*V < b*Z := by
    exact_mod_cast (show (a:ℝ)*V < b*(Z:ℝ) by unfold a b; linarith)
  obtain ⟨hl,hr⟩ := counts h ha hc
  rw [mul_comm _ w,mul_comm _ u]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hr)).trans
    (Paths.length_bound hb hg)

theorem broken {v p : G.Values H}
    (hv : v.fst = -(u:ℤ)) (hw : v.snd = (w:ℤ))
    (hV : p.fst = -(V:ℤ)) (hZ : p.snd = (Z:ℤ)) (h : u*Z = w*V+1) :
    ¬ Refines G.graph v.cost G.graph p.cost := by
  intro hf
  obtain ⟨t,_,ha,hb⟩ := Paths.force hf
  rw [hv,hV] at ha
  rw [hw,hZ] at hb
  push_cast at ha hb
  have hh : (u:ℝ)*Z = (w:ℝ)*V+1 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg u)]

def Necessary (n H L : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (R : X → X → Prop) (c p : X → X → ℝ),
    Fintype.card X = n ∧ (∀ i, R i i) ∧ Normal c ∧ Normal p ∧
    integral R c H ∧ integral R p H ∧ ¬ Refines R c R p ∧
    ∀ k, Fails R c p k → L ≤ k

def Sufficient (n H L : ℕ) :=
  ∀ (X : Type) [Fintype X] (R T : X → X → Prop) (c p : X → X → ℝ),
    Fintype.card X = n → (∀ i, T i i) → Normal c → Normal p → integral R c H →
    (Refines R c T p ↔ Checks R c T p L)

def Optimal (n H L : ℕ) := Necessary n H L ∧ Sufficient n H L

theorem minimal (h : Necessary n H L) (hs : Sufficient n H m) : L ≤ m := by
  obtain ⟨X,fin,R,c,p,hn,hr,hc,hp,hi,_,hf,hl⟩ := h
  by_contra! h
  apply hf
  apply (hs X R R c p hn hr hc hp hi).mpr
  intro k hk x y hb he
  refine ⟨he.1,le_of_not_gt (fun h' => ?_)⟩
  exact h.not_ge ((hl k ⟨x,y,hb,he,h'⟩).trans hk)

theorem delay (G : Paths) (hu : 0 < u) (hw : 0 < w) (hc : u.Coprime w)
    (ha : u ≤ (G.l+G.x)*H) (hb : w ≤ G.b*H) (ht : u+w ≤ (G.x+(G.b-G.l))*H) :
    Necessary G.sites H ((G.l+G.x)*w+G.b*u) := by
  obtain ⟨V,Z,hV,_,hZ,he⟩ := bezout hu hw hc
  obtain ⟨v,hv,hw'⟩ := assign ha hb ht
  obtain ⟨p,hp,hz⟩ := assign (hV.le.trans ha) (hZ.trans hb)
    ((Nat.add_le_add hV.le hZ).trans ht)
  exact ⟨G.Vertex,inferInstance,G.graph,v.cost,p.cost,Fintype.card_fin _,G.refl,v.norm,p.norm,
    v.bounded,p.bounded,broken hv hw' hp hz he,fun _ => late hv hw' hp hz he⟩

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
