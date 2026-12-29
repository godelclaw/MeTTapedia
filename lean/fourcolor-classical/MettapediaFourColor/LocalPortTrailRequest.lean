import MettapediaFourColor.LocalPortTrailPaths

/-!
# When partial bit requests extend by switching whole old components
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {a b : Ink} {D : W → F2 → Prop}

/-- Only visited vertices carry requests. Several subgraphs can
contribute requests at the same vertex. -/
def Consistent (H : SimpleGraph W) (p : W → Ink) (a b : Ink) (D : W → F2 → Prop) :=
  ∀ ⦃i j r s⦄, (chains H p a).Reachable i j → D i r → D j s →
    bit b (p i) + r = bit b (p j) + s

def Meets (q : W → Ink) (b : Ink) (D : W → F2 → Prop) :=
  ∀ ⦃i r⦄, D i r → bit b (q i) = r

theorem consistent (nb : b ≠ 0) (ok : Vertex.Proper H p) (e : Cube.Phase H p q a)
    (m : Meets q b D) :
    Consistent H p a b D := by
  intro i j r s path x y
  rw [← m x,← m y]
  exact (show ∀ b x y u v : Ink, b ≠ 0 → x+y = u+v →
    bit b x + bit b y = bit b u + bit b v by decide +kernel) _ _ _ _ _ nb (e.constant ok path)

def wants (H : SimpleGraph W) (p : W → Ink) (a b : Ink)
    (D : W → F2 → Prop) (i : W) :=
  ∃ j r, (chains H p a).Reachable i j ∧ D j r ∧ bit b (p j) ≠ r

private theorem next {i j : W} (e : (chains H p a).Adj i j)
    (h : wants H p a b D j) : wants H p a b D i := by
  obtain ⟨v,r,link,t,n⟩ := h
  exact ⟨v,r,e.reachable.trans link,t,n⟩

theorem support (ok : Vertex.Proper H p) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (d : Consistent H p a b D) : ∃ q, Cube.Phase H p q a ∧ Meets q b D ∧
      ∀ i, p i ≠ q i ↔ wants H p a b D i := by
  classical
  let q (i) := if wants H p a b D i then p i + a else p i
  have force : ∀ a x y : Ink, x+a = y → x+y = a := by decide +kernel
  refine ⟨q,⟨na,?_,?_⟩,?_,?_⟩
  · intro i j h e
    unfold q at e
    split at e <;> rename_i f <;> split at e <;> rename_i g
    · exact ok h (add_right_cancel e)
    · exact g (next (H := H) (p := p) ⟨h.symm,(add_comm _ _).trans (force _ _ _ e)⟩ f)
    · exact f (next (H := H) (p := p) ⟨h,(add_comm _ _).trans (force _ _ _ e.symm)⟩ g)
    exact ok h e
  · intro i
    unfold q
    split <;> simp
  · intro i r pin
    unfold q
    split
    · rename_i h
      obtain ⟨j,s,path,t,n⟩ := h
      have e := d path pin t
      have v : bit b (p i) ≠ r := (show ∀ x y r s : F2, x+r = y+s → y ≠ s → x ≠ r
        by decide +kernel) _ _ _ _ e n
      exact (show ∀ a b x : Ink, ∀ r : F2, a ≠ 0 → b ≠ 0 → a ≠ b →
        bit b x ≠ r → bit b (x+a) = r by decide +kernel) _ _ _ _ na nb ne v
    rename_i h
    exact Classical.byContradiction fun n => h ⟨i,r,.rfl,pin,n⟩
  intro i
  unfold q
  split
  · rename_i h
    exact iff_of_true ((show ∀ x a : Ink, a ≠ 0 → x ≠ x+a by decide +kernel) _ _ na) h
  rename_i h
  exact iff_of_false (fun n => n rfl) h

theorem assign (ok : Vertex.Proper H p) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (d : Consistent H p a b D) : ∃ q, Cube.Phase H p q a ∧ Meets q b D := by
  obtain ⟨q,h,m,_⟩ := support ok na nb ne d
  exact ⟨q,h,m⟩

theorem forced (ok : Vertex.Proper H p) (e : Cube.Phase H p q a)
    (m : Meets q b D) {i : W} (h : wants H p a b D i) : p i ≠ q i := by
  obtain ⟨j,r,path,t,n⟩ := h
  intro eq
  have v := e.constant ok path
  have d : p j = q j := (show ∀ x y z u : Ink, x = y → x+y = z+u → z = u by
    decide +kernel) _ _ _ _ eq v
  exact n ((congrArg (bit b) d).trans (m t))

theorem requests (ok : Vertex.Proper H p) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    (∃ q, Cube.Phase H p q a ∧ Meets q b D) ↔ Consistent H p a b D :=
  ⟨fun ⟨_,e,m⟩ => consistent nb ok e m,assign ok na nb ne⟩

end
end FourColor.Augment.Local.Port.Vertex.Trail
