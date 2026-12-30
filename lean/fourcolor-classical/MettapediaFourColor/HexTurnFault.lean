import MettapediaFourColor.HexTurnInitial

/-!
# A weak palette assignment with only one incorrect shade edge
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

/-- The zero side is already shaded. On the other side exactly xy
violates the original shade assignment. -/
structure Fault (G : SimpleGraph V) (l p : V → F2) (x y : V) : Prop where
  edge : G.Adj x y
  first : l x = 1
  second : l y = 1
  side : HalfField G l 0
  same : p x = p y
  unique : ∀ ⦃u v⦄, G.Adj u v → l u = 1 → l v = 1 → p u = p v →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- A split of the four colours, chosen to put the conflict on side one. -/
def splitBit (a b v : Paint) : F2 := if v = a ∨ v = b then 1 else 0

def splitPaint (a b v : Paint) : Paint := (splitBit a b v, shadeOf a b v)

theorem split_inj {a b : Paint} (n : a ≠ b) : Function.Injective (splitPaint a b) :=
  fun ⦃u v⦄ => (show ∀ a b u v : Paint, a ≠ b → splitPaint a b u = splitPaint a b v → u = v
    by decide +kernel) a b u v n

def Companion (G : SimpleGraph V) (f : V → Paint) (x y : V) (b : Paint) :=
  b ≠ f x ∧ ∀ ⦃v⦄, G.Adj x v → G.Adj y v → b ≠ f v

variable {f : V → Paint} {b : Paint}

theorem conflict_cut (adj : G.Adj x y) (defect : Defect G x y f)
    (fresh : Companion G f x y b) :
    Fault G (splitBit (f x) b ∘ f) (shadeOf (f x) b ∘ f) x y := by
  let L := splitBit (f x) b ∘ f
  let P := shadeOf (f x) b ∘ f
  have one : L x = 1 := by simp [L,splitBit]
  have two : L y = 1 := by simpa only [L,Function.comp_apply,← defect.1] using one
  have collision {i j} (ij : G.Adj i j) (eq : L i = L j) (d : P i = P j) :
      i = x ∧ j = y ∨ i = y ∧ j = x :=
    defect.2 ij (split_inj fresh.1.symm (Prod.ext eq d))
  have side {i j k} (ij : G.Adj i j) (jk : G.Adj j k) (ki : G.Adj k i)
      (e : L i = L j) (w : L j = L k) : P i ≠ P j := by
    have low {t} (a : G.Adj x t) (b' : G.Adj y t) : L t = 0 := by
      have n : f t ≠ f x := by
        intro v
        rcases defect.2 a v.symm with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact b'.ne rfl
        exact a.ne rfl
      simp [L,splitBit,n,(fresh.2 a b').symm]
    intro z
    rcases collision ij e z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact one_ne_zero (two.symm.trans (w.trans (low ki.symm jk)))
    exact one_ne_zero (one.symm.trans (w.trans (low jk ki.symm)))
  refine ⟨adj,one,two,⟨?_,P,?_⟩,congrArg (shadeOf (f x) b) defect.1,
    fun _ _ e i j => collision e (i.trans j.symm)⟩
  · intro i j k ij jk ki e w
    have z := (e.trans w).symm
    exact side ij jk ki e w (common_bit (side ki ij jk z e) (side jk ki ij w z).symm)
  intro i j ij e w d
  rcases collision ij (e.trans w.symm) d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact zero_ne_one (e.symm.trans one)
  exact zero_ne_one (e.symm.trans two)

theorem companion_exists [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
    (f : V → Paint) (e : G.Adj x y) : ∃ t, Companion G f x y t := by
  let _ : NeZero (G.degree x) := ⟨(lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x)).ne'⟩
  obtain ⟨s,o,rfl⟩ := RimAt.around geo (k := G.degree x) rfl e
  obtain ⟨d,a,b,c⟩ := (show ∀ h i j : Paint, ∃ t, t ≠ h ∧ t ≠ i ∧ t ≠ j
    by decide +kernel) (f x) (f (s 1)) (f (s (-1)))
  refine ⟨d,a,?_⟩
  intro v i j
  have r1 := o.order 0
  have last := o.order (-1)
  rw [zero_add] at r1
  rw [neg_add_cancel] at last
  rcases geo.triangle_facial _ _ _ e j i.symm with t|t
  · rwa [corner_right_unique t last]
  rwa [corner_left_unique t r1]

end
end FourColor.HexTurn
