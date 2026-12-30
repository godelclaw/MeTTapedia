import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderModel

/-!
# A worst case for unit costs with all transitions allowed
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

theorem full_unit (hn : 3 ≤ n) : Full n 1 (cutoff n 1) := by
  let t := (n+1)/2
  let s := (n+2)/2
  have ht : 2 ≤ t := by unfold t; omega
  have hs : t ≤ s := by unfold t s; omega
  have hi : s ≤ t+1 := by unfold t s; omega
  have he : t+s = n+1 := by unfold t s; omega
  let G : Paths := ⟨t-1,t,s,ht,ht.trans hs,by omega⟩
  have hn' : G.sites = n := by change t+s-1 = n; omega
  have hl : (G.l+G.x)*s+G.b*1 = cutoff n 1 := by
    change (t-1+t)*s+s*1 = _
    rw [cutoff,← he,mul_one,mul_one,add_mul,Nat.sub_mul,one_mul]
    have h : (t+s)^2/2 = t*s+t*s := by
      rcases (show s = t ∨ s = t+1 by omega) with hh|hh <;>
        rw [hh] <;> ring_nf <;> omega
    rw [h]
    have := Nat.le_mul_of_pos_left s (by omega : 0 < t)
    omega
  rw [← hl,← hn']
  exact full G (by decide) (by decide) (by omega) (Nat.coprime_one_left _)
    (by change 1 ≤ (t-1+t)*1; omega) (by simp [G])
    (by change 1+s ≤ (t+(s-(t-1)))*1; omega)

theorem Full.first (h : Full n H L) (hs : Sufficient n H L) :
    ∃ (X : Type) (_ : Fintype X) (c p : X → X → ℝ),
      Fintype.card X = n ∧ Table c p H L ∧ Fails (allEdges X) c p L := by
  obtain ⟨X,fin,c,p,hn,ht⟩ := h
  have hf := (hs X _ _ c p hn (fun _ => trivial) ht.source ht.target ht.input).not.mp ht.fails
  unfold Checks at hf
  push Not at hf
  obtain ⟨k,hk,x,y,hb,hc,hp⟩ := hf
  have hg : Fails (allEdges X) c p k :=
    ⟨x,y,hb,hc,lt_of_not_ge (fun hh => hp ⟨hc.1,hh⟩)⟩
  exact ⟨X,fin,c,p,hn,ht,(hk.antisymm (ht.first _ hg)) ▸ hg⟩

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
