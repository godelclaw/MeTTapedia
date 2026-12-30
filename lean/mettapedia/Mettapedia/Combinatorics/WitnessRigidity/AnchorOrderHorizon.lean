import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFeasibility
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderObstruction

/-!
# A quadratic test length with arbitrary real target costs and changing feasibility
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D : Cycle R} {l x y u w H : ℕ}

def Checks (R : X → X → Prop) (c : X → X → ℝ) (T : X → X → Prop)
    (p : X → X → ℝ) (m : ℕ) :=
  ∀ n, n ≤ m → ∀ x y : Fin n → X, Balanced univ x y →
    Dangerous R c (Fin n) x y → Dangerous T p (Fin n) x y

theorem Checks.excludes (h : Checks R c R p m) (hn : n ≤ m) (hf : Fails R c p n) : False := by
  obtain ⟨x,y,hb,hr,he⟩ := hf
  exact he.not_ge (h _ hn x y hb hr).2

theorem fails (h : Fails R c p n) : ¬ Refines R c R p := by
  obtain ⟨x,y,hb,hr,he⟩ := h
  exact fun hf => he.not_ge (hf _ x y hb hr).2

variable [Fintype X]

theorem enough (hc : Normal c) (hp : Normal p) (h : integral R c H)
    (hn : Fintype.card X ≤ m)
    (hs : ∀ l x y u w, Shape (Fintype.card X) H l x y u w → span l x y u w ≤ m)
    (ht : Checks R c R p m) : Refines R c R p := by
  by_contra hf
  rcases obstruction hc hp h hf with ⟨k,hk,hf⟩|⟨l,x,y,u,w,hu,hf⟩
  · exact ht.excludes (hk.trans hn) hf
  exact ht.excludes (hs _ _ _ _ _ hu) hf

theorem adequate (hc : Normal c) (hp : Normal p) (h : integral R c H)
    (hT : ∀ i, T i i) (hn : Fintype.card X ≤ m)
    (hs : ∀ l x y u w, Shape (Fintype.card X) H l x y u w → span l x y u w ≤ m) :
    Refines R c T p ↔ Checks R c T p m := by
  refine ⟨fun h n _ => h n,fun ht => split.mpr ⟨enough hc hp h hn hs ?_,
    enough hc (standard hT) h hn hs ?_⟩⟩
  · exact fun n hn x y hb he => ⟨he.1,(ht _ hn x y hb he).2⟩
  exact fun n hn x y hb he => ⟨he.1,(power_iff T x y).mp (ht _ hn x y hb he).1⟩

theorem large (hn : 0 < H) (n : ℕ) : n ≤ cutoff n H := by
  unfold cutoff
  apply le_trans _ (Nat.le_mul_of_pos_right _ hn)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  nlinarith

theorem horizon (hc : Normal c) (hp : Normal p) (h : integral R c H)
    (hT : ∀ i, T i i) (hn : 0 < H) :
    Refines R c T p ↔ Checks R c T p (cutoff (Fintype.card X) H) :=
  adequate hc hp h hT (large hn _) (fun _ _ _ _ _ s => s.cut)

theorem zero (hc : Normal c) (hp : Normal p) (h : integral R c 0)
    (hT : ∀ i, T i i) :
    Refines R c T p ↔ Checks R c T p (Fintype.card X) :=
  adequate hc hp h hT le_rfl fun _ _ _ _ _ s => by
    have := s.first
    simp at this
    exact (s.left.ne' this).elim

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
