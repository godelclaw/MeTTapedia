import MettapediaFourColor.HexLayerSide

/-!
# Contracting an arbitrary interior to two adjacent poles
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

abbrev Node := Fin 8
def ring (i : Fin 6) : Node := ⟨i.val,by omega⟩

def links : List (Node × Node) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(6,7),
   (6,0),(6,1),(6,2),(6,3),(7,3),(7,4),(7,5),(7,0)]

abbrev line (i j : Node) := (i,j) ∈ links ∨ (j,i) ∈ links

def pairCap : SimpleGraph Node where
  Adj := line
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨show ∀ i : Node, ¬ line i i by decide +kernel⟩

theorem next (i) : pairCap.Adj (ring i) (ring (i + 1)) :=
  (show ∀ i, line (ring i) (ring (i + 1)) by decide +kernel) i

variable {L R : Set W}

def pairBlocks (z : Fin 6 → W) (L R : Set W) (i : Node) : Set W :=
  if h : i.val < 6 then {z ⟨i.val,h⟩} else if i = 6 then L else R

theorem ring_at (i) : pairBlocks z L R (ring i) = {z i} := dite_eq_left i.isLt

theorem classes (j : Node) : (∃ i, j = ring i) ∨ j = 6 ∨ j = 7 :=
  (show ∀ j, (∃ i, j = ring i) ∨ j = 6 ∨ j = 7 by decide +kernel) j

variable (s : Fence H A B z) (p : Poles H B z L R)
include s p

omit s in
theorem exposed {i} (m : v ∈ pairBlocks z L R i) (h : v ∉ B) :
    ∃ j, ring j = i ∧ z j = v := by
  rcases classes i with ⟨j,rfl⟩|rfl|rfl
  · rw [ring_at] at m
    exact ⟨j,rfl,Eq.symm m⟩
  · exact (h (p.left m)).elim
  exact (h (p.right m)).elim

theorem branch_pair : Branches H (pairBlocks z L R) := by
  obtain ⟨x,g,y,h,_⟩ := p.link
  constructor
  · intro i
    rcases classes i with ⟨j,rfl⟩|rfl|rfl
    · rw [ring_at]; exact ⟨_,rfl⟩
    · exact ⟨x,g⟩
    · exact ⟨y,h⟩
  · intro i
    rcases classes i with ⟨j,rfl⟩|rfl|rfl
    · rw [ring_at]; exact singleton_solid H _
    · exact p.solidL
    · exact p.solidR
  intro i j v a b
  by_cases d : v ∈ B
  · have f {t} (m : v ∈ pairBlocks z L R t) : t = 6 ∨ t = 7 := by
      rcases classes t with ⟨l,rfl⟩|k
      · rw [ring_at] at m
        exact ((s.outside l).2 ((show v = z l from m) ▸ d)).elim
      exact k
    rcases f a with rfl|rfl <;> rcases f b with rfl|rfl
    · rfl
    · exact (Set.disjoint_left.mp p.apart a b).elim
    · exact (Set.disjoint_left.mp p.apart b a).elim
    · rfl
  obtain ⟨t,rfl,k⟩ := exposed p a d
  obtain ⟨l,rfl,r⟩ := exposed p b d
  exact congrArg ring (s.dist (k.trans r.symm))

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
