import MettapediaFourColor.HexTurnMiddle

/-!
# Shading all newly assigned sites at the same time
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

def OutsideShade (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x y⦄, l x = r x → l y = r y → G.Adj x y → r x = c → r y = c → p x ≠ p y

def AlternatingOn (G : SimpleGraph V) (l r w : V → F2) :=
  ∀ ⦃x y⦄, Mark l r x → Mark l r y → G.Adj x y → w x ≠ w y

theorem Shading.outside (hp : Shading G r c p) : OutsideShade G l r c p :=
  fun _ _ _ _ e => hp e

theorem Shading.from_left (hp : Shading G l c p) : OutsideShade G l r c p :=
  fun _ _ fx fy e a b => hp e (fx.trans a) (fy.trans b)

theorem Shading.cover (hp : Shading G r c p) (e : r x = c) : CoverAt G l r c p x :=
  fun _ _ a b _ _ j k => common_bit (hp a e j) (hp b e k)

theorem CoverAt.place (h : CoverAt G l r c p x) :
    ∃ b : F2, ∀ y, G.Adj x y → l y = r y → r y = c → b ≠ p y := by
  by_cases e : ∃ y, G.Adj x y ∧ l y = r y ∧ r y = c
  · obtain ⟨y,a,fy,ey⟩ := e
    refine ⟨1+p y,fun z b fz ez => ?_⟩
    rw [← h a b fy fz ey ez]
    exact fun eq => one_ne_zero (add_right_cancel (eq.trans (zero_add _).symm))
  exact ⟨0,fun y a fy ey => (e ⟨y,a,fy,ey⟩).elim⟩

/-- All marked edges join different palettes. Once the unmarked
shades pass the comparisons, place arbitrary valid shades in parallel. -/
theorem fill_shades {w : V → F2}
    (outside : OutsideShade G l r c p)
    (fix : ∀ x, l x = r x → w x = r x) (stripe : AlternatingOn G l r w)
    (cover : ∀ x, Mark l r x → w x = c → CoverAt G l r c p x) :
    ∃ q, Shading G w c q ∧ ∀ x, l x = r x → q x = p x := by
  have place (x) : ∃ b : F2, Mark l r x → w x = c →
      ∀ y, G.Adj x y → l y = r y → r y = c → b ≠ p y := by
    by_cases ok : Mark l r x ∧ w x = c
    · obtain ⟨b,t⟩ := (cover x ok.1 ok.2).place
      exact ⟨b,fun _ _ => t⟩
    exact ⟨0,fun u v => (ok ⟨u,v⟩).elim⟩
  choose v hv using place
  let q (x) := if l x = r x then p x else v x
  have old (x) (eq : l x = r x) : q x = p x := by simp [q,eq]
  refine ⟨q,?_,old⟩
  intro x y e a b
  by_cases fx : l x = r x
  · rw [old x fx]
    have rx : r x = c := (fix x fx).symm.trans a
    by_cases fy : l y = r y
    · rw [old y fy]
      exact outside fx fy e rx ((fix y fy).symm.trans b)
    simp only [q,ite_eq_right fy]
    exact (hv y fy b x e.symm fx rx).symm
  by_cases fy : l y = r y
  · rw [old y fy]
    simp only [q,ite_eq_right fx]
    exact hv x fx a y e fy ((fix y fy).symm.trans b)
  exact (stripe fx fy e (a.trans b.symm)).elim

/-- The two outside posts already see a common place where their
shades have to agree. -/
def Bridged (G : SimpleGraph V) (l r : V → F2) (x : V) :=
  ∀ ⦃u v⦄, G.Adj x u → G.Adj x v → l u = r u → l v = r v → r u = r v → u ≠ v →
    ∃ y, G.Adj x y ∧ Mark l r y ∧ G.Adj y u ∧ G.Adj y v

section
variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include geo h

theorem Web.left_middle (hp : Shading G l 0 p) (dx : Mark l r x) (z : r x = 0)
    (reach : Bridged G l r x) : CoverAt G l r 0 p x := by
  intro u v a b fu fv j k
  by_cases n : u = v
  · rw [n]
  obtain ⟨y,e,dy,yu,yv⟩ := reach a b fu fv (j.trans k.symm) n
  have zero : l y = 0 := (common_bit (h.stripe geo dx dy e).symm (Ne.symm dy)).symm.trans z
  exact common_bit (hp yu zero (fu.trans j)) (hp yv zero (fv.trans k))

theorem Web.right_middle (hp : Shading G r 1 p) (dx : Mark l r x) (z : r x = 0)
    (reach : Bridged G l r x) : CoverAt G l r 1 p x := by
  intro u v a b fu fv j k
  by_cases n : u = v
  · rw [n]
  obtain ⟨y,e,dy,yu,yv⟩ := reach a b fu fv (j.trans k.symm) n
  have one : r y = 1 :=
    common_bit (h.stripe geo dx dy e) (fun d => zero_ne_one (z.symm.trans d))
  exact common_bit (hp yu one j) (hp yv one k)

end

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.left_middle (hp : Shading G l 0 p) (dx : Mark l r x) (z : r x = 0)
    (t : ¬ Tip G l r x) : CoverAt G l r 0 p x :=
  h.web.left_middle geo hp dx z (fun _ _ => h.across geo dx t)

theorem Wires.right_middle (hp : Shading G r 1 p) (dx : Mark l r x) (z : r x = 0)
    (t : ¬ Tip G l r x) : CoverAt G l r 1 p x :=
  h.web.right_middle geo hp dx z (fun _ _ => h.across geo dx t)

end
end FourColor.HexTurn
