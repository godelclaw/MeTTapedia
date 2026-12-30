import MettapediaFourColor.HexTurnClosest

/-!
# Crossed comparisons at the endpoint of a path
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
open FourColor.Augment.Local Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- Only one vertex is deleted. Nothing about the shape outside
its five neighbours is assumed here. -/
def DiskCuts (R : Data G) :=
  ∀ ⦃x⦄ ⦃z : Fin 5 → V⦄, RimAt R x z → Divides (removeSites G (· = x)) z

private theorem tip_intervals :
    ∀ j : Fin 5, j ≠ 1 →
      (¬ (between 1 j 1 ↔ between 1 j 3)) ∨
      (¬ (between 1 j 2 ↔ between 1 j 4)) := by
  decide +kernel

/-- Two crossed comparisons cannot both be fixed, because a
separating cut entered at the first gap exits at a different gap. -/
theorem tip_cut (disk : Divides (removeSites G (· = x)) z) (u : r (z 1) ≠ r (z 2)) :
    ∃ f, Quiet G (· = x) r f ∧ (f (z 1) ≠ f (z 3) ∨ f (z 2) ≠ f (z 4)) := by
  let value := fun v : V => ((r v,0) : Ink)
  have read (a) : bit (0,1) (value a) = r a :=
    (show ∀ x : F2, bit (0,1) (x,0) = x by decide +kernel) _
  have jump : FourColor.Augment.Local.Port.Dual.Turn (value ∘ z) (0,1) 1 := by
    simp only [FourColor.Augment.Local.Port.Dual.Turn,Function.comp_apply,read]
    exact u
  obtain ⟨j,hj,_,f,quiet,hit⟩ := disk value (0,1) _ jump
  refine ⟨f,fun _ _ a b e u => quiet ⟨a,b,e⟩ (by rw [read,read,u]),?_⟩
  have split (m n) (no : ¬ (between 1 j m ↔ between 1 j n)) :
      f (z m) ≠ f (z n) := by
    intro eq
    exact no ((hit m).symm.trans (by rw [eq]; exact hit n))
  exact (tip_intervals j hj).imp (split _ _) (split _ _)

def Freedom (G : SimpleGraph V) (l r : V → F2) (c : F2) (x : V) :=
  ∀ p : V → F2, ∃ f, Quiet G (· = x) r f ∧ CoverAt G l r c (p+f) x

theorem freedom_of_pair {f : V → F2} (flip : Quiet G (· = x) r f) (n : f u ≠ f v)
    (pair : ∀ a, G.Adj x a → l a = r a → r a = c → a = u ∨ a = v) :
    Freedom G l r c x := by
  intro p
  have get : ∃ g, Quiet G (· = x) r g ∧ (p+g) u = (p+g) v := by
    by_cases ok : p u = p v
    · exact ⟨0,fun _ _ _ _ _ _ => rfl,by rw [add_zero,ok]⟩
    refine ⟨f,flip,?_⟩
    have eq := ((f2_add_eq_one_iff_ne _ _).mpr ok).trans
      ((f2_add_eq_one_iff_ne _ _).mpr n).symm
    rw [Pi.add_apply,Pi.add_apply]
    calc
      _ = p v + f v + (p u + p v) + (f u + f v) := by
        rw [← add_zero (p u + f u),← zmod2_add_self (p v + f v)]
        abel
      _ = _ := by rw [eq,add_assoc,zmod2_add_self,add_zero]
  obtain ⟨g,b,e⟩ := get
  refine ⟨g,b,?_⟩
  intro a d xa xd fa fd ca cd
  rcases pair a xa fa ca with rfl|rfl <;> rcases pair d xd fd cd with rfl|rfl <;> grind

section
variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include geo h

/-- At every tip, one side can always make its comparison by
rephasing whole components in the complement of the tip. -/
theorem Web.tip_freedom (five : G.degree x = 5) (disks : DiskCuts R)
    (dx : Mark l r x) (t : Tip G l r x) :
    Freedom G l r 0 x ∨ Freedom G l r 1 x := by
  obtain ⟨y,e,dy⟩ := follow geo h.s h.t dx five
  obtain ⟨z,a,rfl⟩ := RimAt.around geo five e
  obtain ⟨_,u,v,d⟩ := h.tip_rim geo dx a dy t
  obtain ⟨f,q,cut⟩ := tip_cut (disks a) d
  have w : Freedom G l r (r (z 1)) x ∨ Freedom G l r (r (z 2)) x := by
    have pair (i) (fx : l (z i) = r (z i)) :
        (r (z i) = r (z 1) → z i = z 1 ∨ z i = z 3) ∧
        (r (z i) = r (z 2) → z i = z 2 ∨ z i = z 4) := by
      fin_cases i
      · exact (dy fx).elim
      exacts [⟨fun _ => .inl rfl,fun x => (d x).elim⟩,
        ⟨fun x => (d x.symm).elim,fun _ => .inl rfl⟩,
        ⟨fun _ => .inr rfl,fun x => (d (u.trans x)).elim⟩,
        ⟨fun x => (d (x.symm.trans v.symm)).elim,fun _ => .inr rfl⟩]
    rcases cut with left|right
    · refine .inl (freedom_of_pair q left ?_)
      intro j e fix
      obtain ⟨i,rfl⟩ := a.covers e
      exact (pair i fix).1
    refine .inr (freedom_of_pair q right ?_)
    intro j e fix
    obtain ⟨i,rfl⟩ := a.covers e
    exact (pair i fix).2
  rcases w with w|w
  · rcases one_of_two zero_ne_one (r (z 1)) with c|c
    · exact .inl (c ▸ w)
    exact .inr (c ▸ w)
  rcases one_of_two zero_ne_one (r (z 2)) with c|c
  · exact .inl (c ▸ w)
  exact .inr (c ▸ w)

end

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.tip_freedom (disks : DiskCuts R) (dx : Mark l r x) (t : Tip G l r x) :
    Freedom G l r 0 x ∨ Freedom G l r 1 x :=
  h.web.tip_freedom geo (h.deg dx) disks dx t

end
end FourColor.HexTurn
