import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderUnitGain

/-!
# The increment above the supporting line counts non-loop steps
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

def time (G : Paths) := G.toll (G.l+G.x:ℕ) G.b (fun i => (G.depth i.val : ℝ))

theorem time_one {i j : G.Vertex} (he : G.graph i j) (hn : i ≠ j) : time G i j = 1 := by
  simp only [time,Paths.toll]
  rcases he with h|⟨rfl,h|h⟩|⟨hne,hp⟩
  · contradiction
  · subst j
    rw [← G.depth_first,show G.root.val = 0 from rfl,Paths.depth_zero]
    simp only [G.different,and_false,ite_false,and_self,ite_true,Nat.cast_zero,Nat.cast_add,
      Nat.cast_one]
    ring
  · subst j
    rw [show G.root.val = 0 from rfl,Paths.depth_zero]
    have hh : (G.depth G.second.val : ℝ) + 1 = G.b := by exact_mod_cast G.depth_second
    simp only [G.different.symm,and_false,ite_false,and_self,ite_true,Nat.cast_zero]
    linarith
  rw [hp,← G.depth_parent i.val ((G.off i).mp hne)]
  simp only [hne,false_and,ite_false,Nat.cast_add,Nat.cast_one]
  ring

def Exact (R : X → X → Prop) (c p : X → X → ℝ) (t δ : ℝ) (f : X → ℝ) :=
  ∀ i j, R i j → i ≠ j → p i j = adjust c t f i j + δ

theorem Exact.band (h : Exact R c p t δ f) (hc : Normal c) (hp : Normal p)
    (hd : 0 ≤ δ) : Band R c p t δ f := by
  intro i j hg
  by_cases hn : i = j
  · subst j
    simp [hc.adjusted t f i,hp i,hd]
  rw [h _ _ hg hn]
  exact ⟨le_add_of_nonneg_right hd,le_rfl⟩

theorem offset (hv : v.fst = -(u:ℤ)) (hw : v.snd = (w:ℤ))
    (hV : q.fst = -(V:ℤ)) (hZ : q.snd = (Z:ℤ))
    (h : Line L u w V Z (G.l+G.x) G.b t δ) :
    ∃ f, Exact G.graph v.cost q.cost t δ f := by
  let f := fun i : G.Vertex =>
    t*v.potential i.val + δ*G.depth i.val - q.potential i.val
  refine ⟨f,?_⟩
  intro i j hg hn
  calc
    q.cost i j = adjust v.cost t f i j + δ*time G i j := by
      simp only [Paths.Values.cost,Paths.Values.fee,adjust,time,Paths.toll,f]
      split_ifs <;> simp only [hv,hw,hV,hZ,Int.cast_add,Int.cast_sub,Int.cast_neg,
        Int.cast_natCast,Int.cast_zero] <;> linarith [h.left,h.right]
    _ = _ := by rw [time_one hg hn,mul_one]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
