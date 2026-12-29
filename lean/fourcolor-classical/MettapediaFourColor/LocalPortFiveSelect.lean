import MettapediaFourColor.LocalPortFiveProduct

/-!
# A joint choice or an actual reinsertion

Start with any proper field off independent pentagons. Either one
sequence of component swaps achieves all specified repeats, or one
sequence fills a centre. An equality path joining adjacent exterior
vertices forces the second outcome.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {z : W → Fin 5 → W} {x : W} {p q : W → Ink}

def Tied (s : Finset W) (z : W → Fin 5 → W) :=
  Relation.EqvGen (fun a b => ∃ x ∈ s, a = z x 0 ∧ b = z x 2)

theorem Tied.agree {u v} (h : Tied s z u v) (a : ∀ x ∈ s, p (z x 0) = p (z x 2)) :
    p u = p v := by
  induction h with
  | rel i j e =>
    obtain ⟨x,hx,rfl,rfl⟩ := e
    exact a x hx
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

variable [DecidableEq W]

def Fill (G : SimpleGraph W) (s : Finset W) (p : W → Ink) :=
  ∃ x ∈ s, ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧ Vertex.Proper (erase G (· ∈ s.erase x)) q

theorem Family.put (f : Family R s z) (hx : x ∈ s)
    (ok : Vertex.Proper (erase G (· ∈ s)) q) (openAt : ¬Full (q ∘ z x)) :
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Vertex.Proper (erase G (· ∈ s.erase x)) r := by
  unfold Full at openAt
  push Not at openAt
  obtain ⟨c,miss⟩ := openAt
  refine ⟨_,isolated hx q c,?_⟩
  have fresh {y} (e : G.Adj x y) :
      Function.update q x c x ≠ Function.update q x c y := by
    obtain ⟨i,rfl⟩ := (f.rim x hx).covers e
    rw [Function.update_self,Function.update_of_ne e.symm.ne]
    exact (miss i).symm
  intro u v e
  by_cases a : u = x
  · subst u; exact fresh e.2.2
  by_cases b : v = x
  · subst v; exact (fresh e.2.2.symm).symm
  rw [Function.update_of_ne a,Function.update_of_ne b]
  exact ok ⟨fun h => e.1 (Finset.mem_erase.mpr ⟨a,h⟩),
    fun h => e.2.1 (Finset.mem_erase.mpr ⟨b,h⟩),e.2.2⟩

variable [Finite W] [G.LocallyFinite]

theorem Family.select (f : Family R s z) (d : Triple.Atlas R)
    (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    Fill G s p ∨ ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧
      Vertex.Proper (erase G (· ∈ s)) q ∧ ∀ x ∈ s, q (z x 0) = q (z x 2) := by
  let := Fintype.ofFinite W
  let E := erase G (· ∈ s)
  let Z := slice E (Vertex.Route E p)
  by_cases h : ∀ q ∈ Z, ∀ x ∈ s, Full (q ∘ z x)
  · right
    have mem : p ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,.refl⟩
    have card : 5 ^ s.card * (hit Z z s).card = Z.card := f.product d (.orbit E p) h
    have pos := Finset.card_pos.mpr (show Z.Nonempty from ⟨p,mem⟩)
    rw [← card] at pos
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
    obtain ⟨w,a⟩ := in_hit hq
    obtain ⟨good,r⟩ := (Finset.mem_filter.mp w).2
    exact ⟨q,r,good,a⟩
  push Not at h
  obtain ⟨q,hq,x,hx,miss⟩ := h
  obtain ⟨good,r⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨u,walk,rest⟩ := f.put hx good miss
  exact .inl ⟨x,hx,u,r.trans walk,rest⟩

theorem Family.close (f : Family R s z) (d : Triple.Atlas R)
    (ok : Vertex.Proper (erase G (· ∈ s)) p) {u v}
    (edge : (erase G (· ∈ s)).Adj u v) (tie : Tied s z u v) : Fill G s p := by
  rcases f.select d ok with win|⟨q,_,good,a⟩
  · exact win
  exact (good edge (tie.agree a)).elim

omit [DecidableEq W] in
theorem family (geo : WheelGeometricDomain.Data R) (deg : ∀ x ∈ s, G.degree x = 5)
    (separate : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    (a : W → W) (beginAt : ∀ x ∈ s, G.Adj x (a x)) :
    ∃ z, Family R s z ∧ ∀ x ∈ s, z x 0 = a x := by
  classical
  have h (x : W) : ∃ l : Fin 5 → W, x ∈ s → RimAt R x l ∧ l 0 = a x := by
    by_cases b : x ∈ s
    · obtain ⟨l,r⟩ := RimAt.around geo (deg x b) (beginAt x b)
      exact ⟨l,fun _ => r⟩
    exact ⟨fun _ => x,fun m => (b m).elim⟩
  choose z hz using h
  exact ⟨z,⟨fun x hx => (hz x hx).1,
    fun x hx i hy => separate x hx _ hy ((hz x hx).1.spoke i)⟩,fun x hx => (hz x hx).2⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
