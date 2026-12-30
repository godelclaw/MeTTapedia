import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOrient

/-!
# From feasible coprime totals to complete price tables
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

structure Valid (v : G.Values H) (L u w : ℕ) : Prop where
  positive : 0 < H
  left : 0 < u
  right : 0 < w
  primitive : u.Coprime w
  fst : v.fst = -(u:ℤ)
  snd : v.snd = (w:ℤ)
  length : L = (G.l+G.x)*w + G.b*u

theorem Valid.data (h : Valid v L u w) :
    ∃ (q : G.Values H) (t δ : ℝ) (f : G.Vertex → ℝ) (V Z : ℕ),
      Line L u w V Z (G.l+G.x) G.b t δ ∧
      Instance G.graph v.cost q.cost H L t δ f ∧ Exact G.graph v.cost q.cost t δ f ∧
      ¬ Refines G.graph (reverse v.cost) G.graph (remainder q.cost v.cost) := by
  obtain ⟨V,Z,hV,hz,hZ,he⟩ := bezout h.left h.right h.primitive
  have ha : u ≤ (G.l+G.x)*H := by
    have := abs_le.mp v.tail
    have hh := abs_le.mp v.long
    rw [h.fst] at hh
    rw [add_mul]
    omega
  have hb : w ≤ G.b*H := by
    have := abs_le.mp v.tail
    have hh := abs_le.mp v.short
    rw [h.snd] at hh
    have hj : G.l*H + (G.b-G.l)*H = G.b*H := by rw [← add_mul,Nat.add_sub_of_le G.join.le]
    omega
  have ht : u+w ≤ (G.x+(G.b-G.l))*H := by
    have hs := abs_le.mp v.short
    have hh := abs_le.mp v.long
    rw [h.fst] at hh
    rw [h.snd] at hs
    rw [add_mul]
    omega
  obtain ⟨q,hq,hq'⟩ := assign (hV.le.trans ha) (hZ.trans hb)
    ((Nat.add_le_add hV.le hZ).trans ht)
  obtain ⟨t,δ,hl⟩ := line (by have := G.left; omega) (by have := G.right; omega)
    hV hz hZ he h.length
  obtain ⟨f,hf⟩ := offset h.fst h.snd hq hq' hl
  refine ⟨q,t,δ,f,V,Z,hl,?_,hf,reversed h.fst h.snd hq hq' he⟩
  exact ⟨G.refl,v.norm,q.norm,v.bounded,fun i j hg => (q.bounded i j hg).1,
    broken h.fst h.snd hq hq' he,hf.band v.norm q.norm hl.step.le,
    hl.multiplier,hl.step,hl.length,height h.positive hl.upper hl.step.le⟩

theorem Valid.full (h : Valid v L u w) : Full G.sites H L := by
  obtain ⟨q,t,δ,f,V,Z,_,hi,_,_⟩ := h.data
  have hh := h.positive
  exact ⟨G.Vertex,inferInstance,_,_,Fintype.card_fin _,hi.extend (u := 0) (v := -1)
    (by simp) (by rw [abs_neg,abs_one]; omega) (by simp)⟩

theorem full (G : Paths) (hH : 0 < H) (hu : 0 < u) (hw : 0 < w) (hc : u.Coprime w)
    (ha : u ≤ (G.l+G.x)*H) (hb : w ≤ G.b*H) (ht : u+w ≤ (G.x+(G.b-G.l))*H) :
    Full G.sites H ((G.l+G.x)*w+G.b*u) := by
  obtain ⟨v,hv,hw'⟩ := assign ha hb ht
  exact Valid.full (v := v) (u := u) (w := w) ⟨hH,hu,hw,hc,hv,hw',rfl⟩

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
