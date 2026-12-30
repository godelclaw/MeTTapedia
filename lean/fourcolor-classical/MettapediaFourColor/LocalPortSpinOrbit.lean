import MettapediaFourColor.LocalPortSpinPull

/-!
# Iteration of a guarded circuit under all changes at a single site
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)} {A : Edges Base}

def lip (i : Fin 5) : Base := ⟨i.val + 1,by omega⟩
def Rim (x : Point n) := ∃ i, foot (lip i) = x

theorem spin_rim (x : Point n) : Rim (spin n x) ↔ Rim x := by
  have t : ∀ i, spinA (lip (i+2)) = lip i := by decide +kernel
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+2,(spin n).injective (by rw [spin_foot,t,e])⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i-2,?_⟩
    rw [spin_foot,← t (i-2),sub_add_cancel]

theorem unspin_rim (x : Point n) : Rim ((spin n).symm x) ↔ Rim x := by
  rw [← spin_rim ((spin n).symm x),Equiv.apply_symm_apply]

theorem transform (h : Stable spinA A) (i j : Point n) :
    (net n A).Adj (spin n i) (spin n j) ↔ (net n A).Adj i j := by
  have t {u v} (e : (net n A).Adj u v) : (net n A).Adj (spin n u) (spin n v) :=
    ⟨(spin n).injective.ne e.1,e.2.imp (spin_link h) (spin_link h)⟩
  have d : fifth (spin n) := fifth_point
  exact ⟨fun e => by simpa only [d i,d j] using t (t (t (t e))),t⟩

theorem stable_none : Stable spinA [] := by intro e a; simp at a

theorem Bounds.forwards (h : Bounds H) : Bounds (pull (spin n) H) :=
  ⟨fun _ _ e => h.1 ((transform stable_none _ _).mpr e),
   fun _ _ e => (transform options_stable _ _).mp (h.2 e)⟩

theorem Bounds.backwards (h : Bounds H) : Bounds (pull (spin n).symm H) := by
  have t {L : Edges Base} (k : Stable spinA L) (i j : Point n) :
      (net n L).Adj ((spin n).symm i) ((spin n).symm j) ↔ (net n L).Adj i j := by
    simpa only [Equiv.apply_symm_apply] using
      (transform k ((spin n).symm i) ((spin n).symm j)).symm
  exact ⟨fun _ _ e => h.1 ((t stable_none _ _).mpr e),
    fun _ _ e => (t options_stable _ _).mp (h.2 e)⟩

inductive Zone (r : Fin 4 → Point n → Ink) : (Point n → Ink) → Prop
  | row (j : Fin 4) : Zone r (r j)
  | left {p} : Zone r p → Zone r (p ∘ spin n)
  | right {p} : Zone r p → Zone r (p ∘ (spin n).symm)

variable {r : Fin 4 → Point n → Ink} {p q : Point n → Ink}

theorem Zone.full (f : ∀ j, Full Rim (r j)) (a : Zone r p) : Full Rim p := by
  induction a with
  | row j => exact f j
  | left _ ih => exact full_pull _ spin_rim ih
  | right _ ih => exact full_pull _ unspin_rim ih

theorem Zone.stay (h : Bounds H) (a : Zone r p)
    (test : ∀ {K : SimpleGraph (Point n)}, Bounds K →
      ∀ i {t}, Solitary K Rim (r i) t → Zone r t)
    (e : Solitary H Rim p q) : Zone r q := by
  induction a generalizing H q with
  | row j => exact test h j e
  | @left p _ ih =>
    have u := solitary_pull _ unspin_rim e
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at u
    have d := (ih h.backwards u).left
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using d
  | @right p _ ih =>
    have u := solitary_pull _ spin_rim e
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at u
    have d := (ih h.forwards u).right
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using d

end
end FourColor.Augment.Local.Port.Vertex.Spin
