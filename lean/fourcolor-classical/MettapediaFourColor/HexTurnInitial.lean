import MettapediaFourColor.HexTurnHits
import MettapediaFourColor.LocalPortMomentMass

/-!
# Every edge supplies a bipartite transversal omitting both its ends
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

private theorem fourth (a b c : Paint) : ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c :=
  (show ∀ a b c : Paint, ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c by decide +kernel) a b c

/-- On the two remaining colours one coordinate always distinguishes them. -/
def shadeOf (a b v : Paint) := if a.1 = b.1 then v.2 else v.1

private theorem shade_inj :
    ∀ a b u v : Paint, a ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      shadeOf a b u = shadeOf a b v → u = v := by
  decide +kernel

/-- Prescribe the omission of both ends of a given edge, hence the
inclusion of both opposite vertices. -/
def MissEdge (G : SimpleGraph V) (x y : V) :=
  ∃ S, Transversal G S ∧ ¬S x ∧ ¬S y

def SidesWithin (G : SimpleGraph V) (x y u v : V) :=
  ∀ a, G.Adj x a → G.Adj y a → a = u ∨ a = v

theorem MissEdge.forced {S : V → Prop} (t : Transversal G S) (a : ¬S x) (b : ¬S y)
    (e : G.Adj x y) (m : G.Adj x u) (n : G.Adj y u) : S u :=
  ((t.1 e n m.symm).resolve_left a).resolve_left b

private theorem pair_repeat {a b c P Q : Paint} (i : a = P ∨ a = Q)
    (j : b = P ∨ b = Q) (k : c = P ∨ c = Q) : a = b ∨ b = c ∨ c = a := by
  grind

/-- The only equal-colour edge is omitted. Exclude its colour and
one colour absent from the edge and its two flanks. Every triangle
then contains one of the two remaining colours. -/
theorem first_hit {p : V → Paint} (defect : Defect G x y p) (e : G.Adj x y)
    (side : SidesWithin G x y u v) : MissEdge G x y := by
  obtain ⟨d,a,b,c⟩ := fourth (p x) (p u) (p v)
  let S (w) := p w ≠ p x ∧ p w ≠ d
  have flank {w} (i : G.Adj x w) (j : G.Adj y w) : S w := by
    refine ⟨?_,?_⟩
    · intro eq
      exact (defect.2 i eq.symm).elim (fun k => j.ne k.2.symm) (fun k => e.ne k.1)
    intro eq
    rcases side _ i j with rfl|rfl
    · exact b eq.symm
    exact c eq.symm
  have edge {i j k} (ij : G.Adj i j) (jk : G.Adj j k) (ki : G.Adj k i)
      (eq : p i = p j) : S k := by
    rcases defect.2 ij eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact flank ki.symm jk
    exact flank jk ki.symm
  have notX : ¬S x := fun z => z.1 rfl
  have notY : ¬S y := fun z => z.1 defect.1.symm
  refine ⟨S,⟨?_,fun w => shadeOf (p x) d (p w),?_⟩,notX,notY⟩
  · intro i j k ij jk ki
    by_contra! no
    have away (w) (m : ¬S w) : p w = p x ∨ p w = d :=
      or_iff_not_imp_left.mpr fun t => Classical.byContradiction fun n => m ⟨t,n⟩
    rcases pair_repeat (away i no.1) (away j no.2.1) (away k no.2.2) with t|t|t
    · exact no.2.2 (edge ij jk ki t)
    · exact no.1 (edge jk ki ij t)
    exact no.2.1 (edge ki ij jk t)
  intro i j ij u v eq
  have same := shade_inj _ _ _ _ a.symm u.1 u.2 v.1 v.2 eq
  exact (defect.2 ij same).elim (fun k => notX (k.1 ▸ u)) (fun k => notY (k.1 ▸ u))

theorem miss_edge [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
    {p : V → Paint} (defect : Defect G x y p) (e : G.Adj x y) : MissEdge G x y := by
  let _ : NeZero (G.degree x) := ⟨(lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x)).ne'⟩
  obtain ⟨z,o,rfl⟩ := RimAt.around geo (k := G.degree x) rfl e
  apply first_hit defect e (u := z 1) (v := z (-1))
  intro w a b
  have r1 := o.order 0
  have last := o.order (-1)
  rw [zero_add] at r1
  rw [neg_add_cancel] at last
  rcases geo.triangle_facial _ _ _ e b a.symm with k|k
  · exact .inr (corner_right_unique k last)
  exact .inl (corner_left_unique k r1)

end
end FourColor.HexTurn
