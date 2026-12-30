import Mettapedia.Combinatorics.WitnessRigidity.ProbeHalt
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact

/-!
# One scan followed by an optional indexed query
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I B A : Type} {L : List I} {w : Bits (I ⊕ B)}

structure Scan (I B A : Type) where
  start : A
  step : A → I → Bool → A
  last : A → B ⊕ Bool

namespace Scan

abbrev State (L : List I) (B A : Type) := (Fin L.length × A) ⊕ B ⊕ Bool

def enter (s : Scan I B A) (L : List I) (k : ℕ) (a : A) : State L B A :=
  if h : k < L.length then .inl (⟨k,h⟩,a) else .inr (s.last a)

def program (s : Scan I B A) (L : List I) : Machine (I ⊕ B) (State L B A) where
  start := s.enter L 0 s.start
  query
    | .inl (k,_) => some (.inl L[k.val])
    | .inr (.inl b) => some (.inr b)
    | .inr (.inr _) => none
  next
    | .inl (k,a), d => s.enter L (k.val+1) (s.step a L[k.val] d)
    | .inr _, d => .inr (.inr d)
  final q := q = .inr (.inr true)

def extra (I : Type) : B ⊕ Bool → List (I ⊕ B)
  | .inl b => [.inr b]
  | .inr _ => []

def answer (w : Bits (I ⊕ B)) : B ⊕ Bool → Bool
  | .inl b => w (.inr b)
  | .inr d => d

def finish (s : Scan I B A) (l : List I) (w : Bits (I ⊕ B)) (a : A) : B ⊕ Bool :=
  s.last (l.foldl (fun c i => s.step c i (w (.inl i))) a)

def path (l : List I) (z : B ⊕ Bool) : List (I ⊕ B) :=
  l.map Sum.inl ++ extra I z

theorem done (s : Scan I B A) (L : List I) (w : Bits (I ⊕ B)) (z : B ⊕ Bool) :
    Halt (s.program L) w (.inr z) (extra I z) (.inr (.inr (answer w z))) := by
  cases z with
  | inl b => exact .ask rfl (.stop rfl)
  | inr d => exact .stop rfl

theorem reads (s : Scan I B A) (L : List I) (w : Bits (I ⊕ B)) (p l : List I)
    (hp : L = p ++ l) (a : A) :
    Halt (s.program L) w (s.enter L p.length a) (path l (s.finish l w a))
      (.inr (.inr (answer w (s.finish l w a)))) := by
  induction l generalizing p a with
  | nil =>
    rw [List.append_nil] at hp
    subst L
    simpa [enter,path,finish] using s.done p w (s.finish [] w a)
  | cons i l ih =>
    have ht : p.length < L.length := by simp [hp]
    have hi : L[p.length] = i := by
      subst L
      simp
    rw [enter,dite_eq_left ht]
    change Halt _ _ _ (Sum.inl i :: path l (s.finish (i::l) w a)) _
    refine Halt.ask (by simp [program,hi]) ?_
    have he := ih (p++[i]) (by simp [hp]) (s.step a i (w (.inl i)))
    rw [List.length_append,List.length_singleton] at he
    simpa only [program,hi,finish,List.foldl_cons] using he

theorem history (s : Scan I B A) (L : List I) (w : Bits (I ⊕ B)) :
    Halt (s.program L) w (s.program L).start (path L (s.finish L w s.start))
      (.inr (.inr (answer w (s.finish L w s.start)))) :=
  s.reads L w [] L rfl s.start

end Scan

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
