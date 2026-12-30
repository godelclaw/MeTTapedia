import MettapediaFourColor.HexTurnCap

/-!
# Bipartite triangle transversals express the two independent tests
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- A set meeting every triangle at least once, inducing a
bipartite subgraph. No conditions on the complement beyond hitting. -/
def Transversal (G : SimpleGraph V) (S : V → Prop) :=
  (∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → S x ∨ S y ∨ S z) ∧
  ∃ q : V → F2, ∀ ⦃x y⦄, G.Adj x y → S x → S y → q x ≠ q y

theorem HalfField.hits (h : HalfField G r c) : Transversal G (fun x => r x = c) := by
  refine ⟨?_,h.2⟩
  intro x y z xy yz zx
  by_contra! no
  exact h.1 xy yz zx (common_bit (Ne.symm no.1) (Ne.symm no.2.1))
    (common_bit (Ne.symm no.2.1) (Ne.symm no.2.2))

def levelFor (S : V → Prop) (c : F2) (x : V) := if S x then c else c+1

theorem level_at {S : V → Prop} : levelFor S c x = c ↔ S x := by
  by_cases on : S x
  · simp [levelFor,on]
  simp [levelFor,on]

theorem Transversal.field {S : V → Prop} (h : Transversal G S) (c : F2) :
    HalfField G (levelFor S c) c := by
  obtain ⟨p,hp⟩ := h.2
  refine ⟨?_,p,fun _ _ xy a b => hp xy (level_at.mp a) (level_at.mp b)⟩
  intro x y z xy yz zx a b
  have sx : levelFor S c x = c := by
    rcases h.1 xy yz zx with v|v|v
    · exact level_at.mpr v
    · exact a.trans (level_at.mpr v)
    exact a.trans (b.trans (level_at.mpr v))
  have u := level_at.mp sx
  have v := level_at.mp (a.symm.trans sx)
  have w := level_at.mp (b.symm.trans (a.symm.trans sx))
  exact hp zx w u (common_bit (hp yz v w) (hp xy u v).symm)

variable [G.LocallyFinite]

/-- At the non-pentagons these two sets partition the vertices.
Pentagons may belong to both or neither. -/
def Complementary (G : SimpleGraph V) [G.LocallyFinite] (S T : V → Prop) :=
  ∀ x, G.degree x ≠ 5 → (S x ↔ ¬T x)

def TwoHits (G : SimpleGraph V) [G.LocallyFinite] :=
  ∃ S T, Transversal G S ∧ Transversal G T ∧ Complementary G S T

theorem TwoHits.halves (hits : TwoHits G) :
    ∃ l r, HalfField G l 0 ∧ HalfField G r 1 ∧ ∀ x, Mark l r x → G.degree x = 5 := by
  obtain ⟨S,T,a,b,h⟩ := hits
  refine ⟨_,_,a.field 0,b.field 1,?_⟩
  intro x e
  by_contra k
  apply e
  by_cases tx : T x
  · have sx : ¬S x := fun v => (h x k).mp v tx
    simp [levelFor,sx,tx]
  have sx := (h x k).mpr tx
  simp only [levelFor,ite_eq_left sx,ite_eq_right tx,zmod2_add_self]

theorem Proper.twoHits {p : V → Paint} (h : Proper G p) : TwoHits G := by
  refine ⟨_,_,(h.half_field 0).hits,(h.half_field 1).hits,?_⟩
  intro x _
  exact ⟨fun e q => zero_ne_one (e.symm.trans q),
    fun n => common_bit (Ne.symm n) one_ne_zero⟩

end
end FourColor.HexTurn
