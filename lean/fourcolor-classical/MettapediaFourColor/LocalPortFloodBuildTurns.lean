import MettapediaFourColor.LocalPortFloodFourAnchors

/-!
# Building a finite strategy from earlier turns
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)}

/-- A turn names its starting word, colour difference and position. Its
replies give either a word and filling or an earlier word. -/
structure Exchange (k : ℕ) where
  word : ℕ
  difference : ℕ
  pos : Fin k
  close : List (ℕ × ℕ)
  more : List ℕ

def Covers (L : Layout n k) (ns : List ℕ) :=
  ∀ v ∈ ns, Reaches L.Ready (digits v)

theorem no_words (L : Layout n k) : Covers L [] := by
  intro _ h
  simp at h

abbrev Exchange.works (L : Layout n k) (ns : List ℕ) (x : Exchange k) :=
  decide (Replies L x.word x.difference x.pos x.close x.more) &&
    x.more.all (fun v => ns.contains v)

def addTurns (xs : List (Exchange k)) (ns : List ℕ) : List ℕ :=
  xs.map Exchange.word ++ ns

theorem Covers.extend {ns : List ℕ} (prev : Covers L ns) (xs : List (Exchange k))
    (ok : xs.all (Exchange.works L ns) = true) : Covers L (addTurns xs ns) := by
  intro v m
  rcases List.mem_append.mp m with h|h
  · obtain ⟨x,p,rfl⟩ := List.mem_map.mp h
    obtain ⟨good,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ p)
    apply one_turn _ _ _ _ _ _ (of_decide_eq_true good)
    intro w b
    exact prev w (by simpa using List.all_eq_true.mp old _ b)
  exact prev v h

theorem Covers.select {ns ws : List ℕ} (prev : Covers L ns)
    (ok : ws.all (fun v => ns.contains v) = true) : Covers L ws := by
  intro v m
  exact prev v (by simpa using List.all_eq_true.mp ok _ m)

theorem start_named (free : 1 ∉ A) (next : 2 ∉ A)
    (test : ∀ w : Word k, Proper w → Layout.Takes A w 0 →
      w 1 = ink 1 → w 2 = ink 2 → Reaches L.Ready w) : L.Strategy A := by
  intro w ok a entry W _ H z ring p good e
  have ab : w 1 ≠ a := mt (entry 1).mp free
  have ac : w 2 ≠ a := mt (entry 2).mp next
  have bc : w 1 ≠ w 2 := by simpa only [one_add_one_eq_two] using ok 1
  let f := relabel a (w 1) (w 2)
  obtain ⟨zero,one,two,inj⟩ := labels a (w 1) (w 2) ab ac bc
  have prop : Proper (f ∘ w) := fun j h => ok j ((inj _ _).mp h)
  have anchor : Layout.Takes A (f ∘ w) 0 :=
    fun j => (show f (w j) = 0 ↔ w j = a by rw [← zero]; exact inj _ _).trans (entry j)
  have path := naming good a (w 1) (w 2)
  obtain ⟨q,r,h⟩ := test (f ∘ w) prop anchor one two ring _ (Vertex.route_proper good path)
    (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
