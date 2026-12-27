import Mettapedia.Combinatorics.WitnessRigidity.ChainGraphBuild

/-!
# From proper edges back to a Boolean run, including the false input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {A X Y : Type*}

noncomputable section

open Node

def decode (c : Colour) : Bool := decide (c = 0)

theorem from_colour : ∀ c : Colour, c ≠ 2 → paint (decode c) = c := by
  unfold paint decode
  decide +kernel

theorem from_bool : ∀ b, decode (paint b) = b := by
  unfold paint decode
  decide +kernel

variable {x : Input A} {c : Node A → Colour} {s : List A} {i : A}

theorem prior (good : proper (Edge (s ++ [i])) c) : proper (Edge s) c :=
  fun _ _ e => good _ _ (.prev _ e)

theorem inspect (n : s ≠ []) (good : proper (Edge (s ++ [i])) c)
    (base : agrees x c) {p : Bool} (h : c (wire s) = paint p) :
    c (wire (s ++ [i])) = paint (decode (c (wire (s ++ [i])))) ∧
    gate p (x i) (decode (c (wire (s ++ [i]))))
      (c (.inner (s.length-1) 0)) (c (.inner (s.length-1) 1)) := by
  let a : Node A := inner (s.length-1) 0
  let b : Node A := inner (s.length-1) 1
  let w : Node A := inner (s.length-1) 2
  have adj (u v) (e : triangle s i u v) := good u v (.here n e)
  have last : c w ≠ 2 := by
    rw [← base.1 2]
    exact adj w (.fixed 2) (by simp [triangle,w])
  rw [wire_next n]
  change c w = paint (decode (c w)) ∧ gate p (x i) (decode (c w)) (c a) (c b)
  refine ⟨(from_colour _ last).symm,?_⟩
  rw [gate,from_colour _ last,← h,← base.2 i]
  exact ⟨adj _ _ (by simp [triangle,a,b]),adj _ _ (by simp [triangle,a,w]),
    adj _ _ (by simp [triangle,b,w]),adj _ _ (by simp [triangle,a]),
    adj _ _ (by simp [triangle,b])⟩

theorem off (base : agrees x c) (good : proper (Edge s) c) (silent : ¬positive x) :
    c (wire s) = 1 := by
  have zero (i) : x i = false := Bool.eq_false_iff.mpr (fun e => silent ⟨i,e⟩)
  induction s using List.reverseRecOn with
  | nil => exact base.1 _
  | append_singleton s i ih =>
    by_cases empty : s = []
    · subst s
      simpa [zero,paint,wire] using base.2 i
    have old : c (wire s) = paint false := ih (prior good)
    obtain ⟨w,t⟩ := inspect empty good base old
    have e := selection _ _ _ _ _ t
    rw [zero] at e
    rw [w,e.elim id id]
    rfl

theorem true_clause (base : agrees x c) (good : proper (closed s) c) : positive x := by
  by_contra silent
  have e := off (s := s) base (fun u v h => good u v (Or.inl h)) silent
  exact good _ _ (Or.inr ⟨rfl,rfl⟩) (e.trans (base.1 _).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
