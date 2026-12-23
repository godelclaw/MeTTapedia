import MettapediaFourColor.LocalPortMasks

/-!
# Lifting a layer mask by actual whole-component exchanges

Keep the same nonzero difference throughout one stage. Each exchange
flips one of the selected components. The colours change while the
component graph stays the same, so the remaining exchanges are still
available.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts
variable {b c : W → F2}

def sweep (H : SimpleGraph W) (a : Ink) :=
  Relation.ReflTransGen (fun p q => ∃ r, q = Vertex.flip H p a r)

def paint (p : W → Ink) (a : Ink) (f : W → F2) (x : W) :=
  if f x = 0 then p x else p x + a

theorem sweep.route (nz : a ≠ 0) (h : sweep H a p q) : Vertex.Route H p q := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨a,nz,step⟩

theorem paint_bit (x : W) : bit a (paint p a b x) = bit a (p x) := by
  unfold paint
  split
  · rfl
  exact (show ∀ x y : Ink, bit y (x+y) = bit y x by decide +kernel) _ _

theorem paint_add (p : W → Ink) (a : Ink) (b c : W → F2) :
    paint (paint p a b) a c = paint p a (b+c) := by
  funext x
  exact (show ∀ y a : Ink, ∀ b c : F2,
    (if c = 0 then (if b = 0 then y else y+a) else (if b = 0 then y else y+a)+a) =
      (if b+c = 0 then y else y+a) by decide +kernel) (p x) a (b x) (c x)

def select (H : SimpleGraph W) (p : W → Ink) (a : Ink) (r v : W) : F2 :=
  if (Vertex.chains H p a).Reachable r v then 1 else 0

theorem mark (p : W → Ink) (a : Ink) (r : W) : select H p a r r = 1 :=
  ite_eq_left (show (Vertex.chains H p a).Reachable r r from .refl _)

theorem one_flip (H : SimpleGraph W) (p : W → Ink) (a : Ink) (r : W) :
    Vertex.flip H p a r = paint p a (select H p a r) := by
  funext x
  by_cases h : (Vertex.chains H p a).Reachable r x <;> simp [Vertex.flip,paint,select,h]

theorem same_select (ok : Vertex.Proper H p) (nz : a ≠ 0) (r : W) :
    Flat H p a (select H p a r) := by
  intro u v e same
  have link : (Vertex.chains H p a).Adj u v := ⟨e,(show ∀ a y z : Ink, a ≠ 0 → y ≠ z →
    bit a y = bit a z → y + z = a by decide +kernel) _ _ _ nz (ok e) same⟩
  have eq : (Vertex.chains H p a).Reachable r u ↔ (Vertex.chains H p a).Reachable r v :=
    ⟨fun h => h.trans link.reachable,fun h => h.trans link.symm.reachable⟩
  simp only [select,eq]

theorem Flat.reach (s : Flat H p a b) {u v : W} (path : (Vertex.chains H p a).Reachable u v) :
    b u = b v := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (s e.1 ((show ∀ x y a : Ink, x+y = a → bit a x = bit a y
        by decide +kernel) _ _ _ e.2))

theorem sweep.read (ok : Vertex.Proper H p) (nz : a ≠ 0) (h : sweep H a p q) :
    ∃ b, Flat H p a b ∧ q = paint p a b := by
  induction h with
  | refl =>
    refine ⟨fun _ => 0,fun _ _ _ _ => rfl,?_⟩
    funext x
    simp [paint]
  | tail path step ih =>
    obtain ⟨r,rfl⟩ := step
    obtain ⟨b,flat,rfl⟩ := ih
    have sb := same_select (Vertex.route_proper ok (sweep.route nz path)) nz r
    rw [one_flip,paint_add]
    refine ⟨_,?_,rfl⟩
    intro x y e same
    have t := sb e (by rw [paint_bit,paint_bit,same])
    rw [Pi.add_apply,Pi.add_apply,flat e same,t]

private def active [Fintype W] (b : W → F2) := Finset.univ.filter fun x => b x ≠ 0

theorem Flat.run [Finite W] (ok : Vertex.Proper H p) (nz : a ≠ 0) (h : Flat H p a b) :
    sweep H a p (paint p a b) := by
  let _ := Fintype.ofFinite W
  induction b using WellFounded.induction
      (measure (fun f : W → F2 => (active f).card)).wf generalizing p with
  | _ b ih =>
    by_cases pick : ∃ r, b r ≠ 0
    · obtain ⟨r,d⟩ := pick
      let c := select H p a r
      have sub (x) (act : (b+c) x ≠ 0) : b x ≠ 0 := by
        intro z
        by_cases t : (Vertex.chains H p a).Reachable r x
        · exact d ((h.reach t).trans z)
        exact act (by simp [c,select,t,z])
      have drop : active (b+c) ⊂ active b := by
        refine ⟨fun x e => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,sub x (Finset.mem_filter.mp e).2⟩,?_⟩
        intro back
        have h := (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨Finset.mem_univ r,d⟩))).2
        apply h
        rw [Pi.add_apply,show c r = 1 from mark _ _ _]
        exact (show ∀ y : F2, y ≠ 0 → y+1 = 0 by decide +kernel) _ d
      have next : Flat H (Vertex.flip H p a r) a (b+c) := by
        intro x y e same
        rw [one_flip,paint_bit,paint_bit] at same
        rw [Pi.add_apply,Pi.add_apply,h e same,show c x = c y from same_select ok nz r e same]
      have path := ih _ (Finset.card_lt_card drop) (Vertex.flip_proper ok) next
      have restore : c+(b+c) = b := by
        funext x
        exact (show ∀ x y : F2, y+(x+y) = x by decide +kernel) _ _
      rw [one_flip,paint_add,show select H p a r + (b+c) = b from restore] at path
      exact .head ⟨r,one_flip _ _ _ _ |>.symm⟩ path
    have done : paint p a b = p := by
      funext x
      exact ite_eq_left (not_not.mp (not_exists.mp pick x))
    rw [done]
    exact .refl

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
