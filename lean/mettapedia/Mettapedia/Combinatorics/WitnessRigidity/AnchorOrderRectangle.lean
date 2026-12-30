import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderGrouped
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBoxes

/-!
# A potential for every product of two positive edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

theorem different : ∀ s : Letter, s ≠ next s := by decide +kernel

theorem positive : ∀ s : Letter, adj s.1 s.2 (next s).2 = true := by decide +kernel

theorem back (s : Letter) : small s (next s) + small (next s) s = 4 := by
  have he : layout.frame.good s (next s) := ⟨rfl,positive s⟩
  rw [small,Frame.round_trip _ (by rfl)]
  simp only [Frame.base,ite_eq_right (different s),ite_eq_left he]
  norm_num

def localPrice (s x : Letter) := if x = s then 0 else small s (next s) - 2

theorem local_eq {x y s : Letter} (hx : inside s x = true) (hy : inside s y = true) :
    small x y = localPrice s y - localPrice s x + (if x = y then 0 else 2) := by
  simp only [inside,Bool.or_eq_true,beq_iff_eq] at hx hy
  rcases hx with h|h <;> rcases hy with g|g <;> subst x y
  · rw [normal_small]
    simp
  · simp [localPrice,(different s).symm,different s]
  · simp [localPrice,(different s).symm]
    linarith [back s]
  rw [normal_small]
  simp

def pairPrice (x y : Pair) := small x.1 y.1 + small x.2 y.2

def potential (k : Bool ⊕ Pair) (x : Pair) :=
  match k with
  | .inl _ => (0 : ℝ)
  | .inr s => localPrice s.1 x.1 + localPrice s.2 x.2

theorem strict {x y : Pair} (hne : x ≠ y) (k : Bool ⊕ Pair)
    (hx : covers x k = true) (hy : covers y k = true) :
    potential k y - potential k x < pairPrice x y := by
  cases k with
  | inl h =>
    obtain ⟨⟨a,p⟩,b,r⟩ := x
    obtain ⟨⟨d,q⟩,e,s⟩ := y
    simp [covers] at hx hy
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hx
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hy
    have hh : p ≠ q := by intro he;apply hne;rw [he]
    simp only [potential,pairPrice,small,diagonal _ hh]
    norm_num
  | inr s =>
    simp only [covers,Bool.and_eq_true] at hx hy
    rw [pairPrice,local_eq hx.1 hy.1,local_eq hx.2 hy.2]
    simp only [potential]
    split_ifs with ha hb
    · exact (hne (Prod.ext ha hb)).elim
    all_goals linarith

theorem cover : Cover (full Pair) pairPrice 4 memberships (fun k => potential (shape k)) :=
  ⟨fun x => (four x).ge,fun _ _ _ hn k hx hy => strict hn (shape k)
    (contained hx) (contained hy)⟩

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
