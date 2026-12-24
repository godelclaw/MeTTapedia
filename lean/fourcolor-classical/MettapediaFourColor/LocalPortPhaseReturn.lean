import MettapediaFourColor.LocalPortPhaseWire
import MettapediaFourColor.LocalPortReturn

/-!
# A joint repair on the sphere with the locked opening

Open the chord 9--10 using a 21-edge return. In the new direction
the two old ends are separated, as are the two new ends. The short
component contains 3 and 10. Two actual walks join opposite pairs.
-/
namespace FourColor.Augment.Local.ReturnMap.Chord
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots Port Dual.Moment.Phase
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

abbrev start := duet (M 0) (M 1)
abbrev first : Ink := (1,0)
abbrev second : Ink := (0,1)

def arc : List V := [20,19,27,43,45,47,46,48,39,35,32,36,28,30,29,25,24,26,31,33]

def value (i j : V) : Ink :=
  (if mate 0 i = j then 0 else 1,if mate 1 i = j then 0 else 1)

theorem read (i j : V) : start s(i, j) = value i j := by
  have eq (s : Fin 3) : (M s).Adj i j ↔ mate s i = j :=
    ⟨fun h => h.1,fun e => e ▸ (valid s).chosen i⟩
  rw [start,duet_read]
  simp [eq,value]

def active (a : Ink) (f : V → V → Ink) (i j : V) :=
  decide (graph.Adj i j ∧ f i j ≠ 0 ∧ f i j ≠ a)

theorem active_iff {a : Ink} {f : Sym2 V → Ink} {r : V → V → Ink}
    (h : ∀ i j, f s(i, j) = r i j) (i j : V) :
    active a r i j ↔ (tracks graph f a).Adj i j := by
  by_cases e : graph.Adj i j
  · rw [on_track e,h]
    simp [active,e]
  exact iff_of_false (by simp [active,e]) (fun w => e w.1)

theorem before : Thread graph (tracks graph start first) 9 10 first (line first 10 9 arc) :=
  read_line (E := active first value) geometry (fun _ _ h => h.1)
    (fun i j => (active_iff read i j).mp) (by decide +kernel)

def field := openAt start (line first 10 9 arc) 9 10 first

def after (i j : V) : Ink :=
  value i j + ((if s(i, j) = s(9, 10) then first else 0) + readLine first 10 s(i, j) 9 arc)

theorem read_after (i j : V) : field s(i, j) = after i j := by
  rw [field,openAt,Pi.add_apply,Pi.add_apply,read,on_edge,eval_line]
  rfl

theorem opened : Two graph 1 3 9 10 field :=
  open_two geometry (paired.flow geometry).toSingle (by decide +kernel)
    (by decide +kernel) (by rw [read]; decide +kernel) before

abbrev route := tracks graph field second

theorem crossed : route.Reachable 1 9 ∧ route.Reachable 3 10 := by
  have fit (i j : V) : active second after i j → route.Adj i j :=
    (active_iff read_after i j).mp
  exact ⟨link (w := [6,14,16,37,34,35,32,31,26,20]) fit (by decide +kernel),
    link (w := [4,2]) fit (by decide +kernel)⟩

def small (i : V) := [2,3,4,10,11,12,13,33].contains i

theorem separated : ¬route.Reachable 1 3 ∧ ¬route.Reachable 9 10 := by
  have close : ∀ i, small i → ∀ t, active second after i (slot i t) →
      small (slot i t) := by decide +kernel
  have keep {i j : V} (b : small i) (p : route.Reachable i j) : small j := by
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact b
    | @tail u v _ a ih =>
      obtain ⟨t,rfl⟩ := cover a.1
      exact close u ih t ((active_iff read_after _ _).mpr a)
  exact ⟨fun h => (show ¬small 1 by decide) (keep (by decide) h.symm),
    fun h => (show ¬small 9 by decide) (keep (by decide) h.symm)⟩

theorem joint : ∃ k, Routed graph second field k :=
  (opened.close_iff geometry (by decide +kernel)).mpr (.inr (.inl crossed))

theorem repaired : TaitColorable graph := by
  obtain ⟨_,r⟩ := joint
  exact colour geometry opened.closed (by decide +kernel) r

end
end FourColor.Augment.Local.ReturnMap.Chord
