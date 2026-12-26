import MettapediaFourColor.LocalPortChamberOpposite

/-!
# The three terminals on the unblocked side are separated

Read the alternating boundary in two triples starting at 0 and
3. If one triple is forced, its three vertices are connected. A
cut next to an opposite terminal separates it from the other two.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

def pos (a : Bool) : Fin 3 → Fin 6 :=
  if a then ![3,5,1] else ![0,2,4]

abbrev ends (z : Fin 6 → W) (a : Bool) := z ∘ pos a
abbrev code (a : Bool) : F2 := if a then 1 else 0

def Span (H : SimpleGraph W) (b : W → F2) (r : Fin 3 → W) :=
  ∀ i j, (graph H b).Reachable (r i) (r j)

def Apart (H : SimpleGraph W) (b : W → F2) (r : Fin 3 → W) :=
  ∀ i j, (graph H b).Reachable (r i) (r j) → i = j

theorem read (alt : Alternates z b) (a : Bool) (i : Fin 3) :
    b (ends z a i) = code a := by
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := alt
  cases a <;> fin_cases i <;>
    first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5

theorem root (h : Side H z a b) :
    ∀ i, i ≠ (0 : Fin 3) → Forced H b (ends z a 0) (ends z a i) := by
  intro i ne
  cases a
  · have l : Left H z b := h.2.2
    fin_cases i
    · exact (ne rfl).elim
    · exact l.1
    exact l.2
  have l : Right H z b := h.2.2
  fin_cases i
  · exact (ne rfl).elim
  · exact l.2
  exact fun q e => (l.1 q e).symm

theorem span (h : Side H z a b) : Span H b (ends z a) := by
  have reach (i) : (graph H b).Reachable (ends z a 0) (ends z a i) := by
    by_cases e : i = 0
    · rw [e]
    exact forces_path h.1 ((read h.2.1 a _).trans (read h.2.1 a _).symm) (root h i e)
  exact fun i j => (reach i).symm.trans (reach j)

private theorem test :
    ∀ a : Bool, ∀ i : Fin 3, ∀ k : Fin 6, k ≠ pos (!a) i →
      (∀ j : Fin 3, between (pos (!a) i) k (pos a 0) ↔ between (pos (!a) i) k (pos a j)) →
      ∀ j : Fin 3, (between (pos (!a) i) k (pos (!a) i) ↔
        between (pos (!a) i) k (pos (!a) j)) → i = j := by
  decide +kernel

theorem apart (disk : Divides H z) (h : Side H z a b) : Apart H b (ends z (!a)) := by
  intro i j path
  obtain ⟨p,l⟩ := h.1
  have next : ∀ a : Bool, ∀ i : Fin 3, ∃ j, pos (!a) i + 1 = pos a j := by decide
  obtain ⟨t,eq⟩ := next a i
  have turn : Turn (p ∘ z) (ink 2) (pos (!a) i) := by
    unfold Turn
    simp only [Function.comp_apply,l.2,eq]
    change b (ends z (!a) i) ≠ b (ends z a t)
    rw [read h.2.1, read h.2.1]
    cases a <;> decide
  obtain ⟨k,ne,_,f,flat,label⟩ := disk p _ _ turn
  have same {u v} (r : (graph H b).Reachable u v) : f u = f v := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => rfl
    | tail _ e ih => exact ih.trans (flat e.1 (by rw [l.2,l.2,e.2]))
  apply test a i k ne _ j
  · rw [← label,← label]
    exact iff_of_eq (congrArg (fun x => x ≠ 0) (same path))
  intro t
  rw [← label,← label]
  exact iff_of_eq (congrArg (fun x => x ≠ 0) (same (span h 0 t)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
