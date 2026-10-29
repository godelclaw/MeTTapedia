import MettapediaFourColor.FanDominoRepair
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Complete exterior witnesses for a paired fan

An arbitrary exterior graph is retained in full. A hub, adjacent to three
retained vertices, is attached to an even path of petals. Consecutive
pairs share a free port; consecutive pairs meet a hat. The two ends also
meet the first and last of the three retained hub neighbours.

When every hat has one colour, the exact direct-extension criterion of
the alternating-boundary Winn reducer is independent of the number of
pairs. Necessity quantifies all possible new hub colours. This is a
reconstruction theorem, not a claim that every Kempe class supplies a
colouring meeting the criterion or that every ambient quotient is valid.
-/

namespace FourColor.PairedFanReconstruction

open Color SimpleGraph FanDominoRepair

variable {V : Type*} {m : ℕ}

abbrev Petal (m : ℕ) := Fin m × Bool
abbrev Vertex (V : Type*) (m : ℕ) := V ⊕ Option (Petal m)

def row : Petal m → Petal m → Prop
  | (i,false), (j,true) => i = j ∨ i.val = j.val + 1
  | (i,true), (j,false) => i = j ∨ i.val + 1 = j.val
  | _, _ => False

instance (p q : Petal m) : Decidable (row p q) := by
  rcases p with ⟨i,l⟩
  rcases q with ⟨j,r⟩
  cases l <;> cases r <;> unfold row <;> infer_instance

private theorem row_symm (x y : Petal m) : row x y → row y x := by
  rcases x with ⟨i,l⟩
  rcases y with ⟨j,r⟩
  cases l <;> cases r <;> simp only [row, eq_comm]
  all_goals tauto

def attachments (a c : V) (hat : Fin (m + 1) → V) (free : Fin m → V) :
    Petal m → Set V
  | (i,false) => {v | v = hat i.castSucc ∨ v = free i ∨ (i.val = 0 ∧ v = c)}
  | (i,true) => {v | v = hat i.succ ∨ v = free i ∨ (i.val + 1 = m ∧ v = a)}

instance [DecidableEq V] (a c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)
    (p : Petal m) : DecidablePred (· ∈ attachments a c hat free p) := by
  rcases p with ⟨i,l⟩
  cases l <;> unfold attachments <;> infer_instance

def target (H : SimpleGraph V) (a b c : V) (hat : Fin (m + 1) → V)
    (free : Fin m → V) : SimpleGraph (Vertex V m) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl v, .inr none | .inr none, .inl v => v = a ∨ v = b ∨ v = c
    | .inl v, .inr (some p) | .inr (some p), .inl v => v ∈ attachments a c hat free p
    | .inr none, .inr (some _) | .inr (some _), .inr none => True
    | .inr none, .inr none => False
    | .inr (some p), .inr (some q) => row p q
  symm := ⟨by
    rintro (u | (_ | p)) (v | (_ | q)) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact row_symm _ _ h⟩
  loopless := ⟨by
    rintro (v | (_ | ⟨i,l⟩)) h
    · exact H.loopless.irrefl _ h
    · exact h
    · cases l <;> exact h⟩

instance [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V) :
    DecidableRel (target H a b c hat free).Adj := by
  rintro (u | (_ | p)) (v | (_ | q)) <;> dsimp only [target] <;> infer_instance

variable (H : SimpleGraph V) (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)

/-- Rebuild every petal while retaining the same entire exterior field. -/
def fill_general (C : H.Coloring Color) (hub : Color) (left right : Fin m → Color)
    (ha : C a ≠ hub) (hb : C b ≠ hub) (hc : C c ≠ hub)
    (leftHat : ∀ i, left i ≠ C (hat i.castSucc))
    (rightHat : ∀ i, right i ≠ C (hat i.succ))
    (path : PathColours hub (C c) (C a) (fun i => C (free i)) left right) :
    (target H a b c hat free).Coloring Color := by
  let value : Vertex V m → Color
    | .inl v => C v
    | .inr none => hub
    | .inr (some (i,false)) => left i
    | .inr (some (i,true)) => right i
  have attach (p : Petal m) (v : V) (hv : v ∈ attachments a c hat free p) :
      value (.inr (some p)) ≠ C v := by
    rcases p with ⟨i,l⟩
    cases l
    · rcases hv with rfl | rfl | ⟨first,rfl⟩
      · exact leftHat i
      · exact path.left_blocked i
      · exact (path.first i first).symm
    · rcases hv with rfl | rfl | ⟨last,rfl⟩
      · exact rightHat i
      · exact path.right_blocked i
      · exact path.last i last
  have proper : ∀ x y, (target H a b c hat free).Adj x y → value x ≠ value y := by
    rintro (u | (_ | ⟨i,l⟩)) (v | (_ | ⟨j,r⟩)) edge
    · exact C.valid edge
    · rcases edge with rfl | rfl | rfl <;> assumption
    · exact (attach ⟨j,r⟩ u edge).symm
    · rcases edge with rfl | rfl | rfl
      · exact ha.symm
      · exact hb.symm
      · exact hc.symm
    · exact False.elim edge
    · cases r
      · exact (path.left_hub j).symm
      · exact (path.right_hub j).symm
    · exact attach ⟨i,l⟩ v edge
    · cases l
      · exact path.left_hub i
      · exact path.right_hub i
    · cases l <;> cases r
      · exact False.elim edge
      · rcases edge with rfl | edge
        · exact path.pair i
        · exact (path.next j i edge.symm).symm
      · rcases edge with rfl | edge
        · exact (path.pair i).symm
        · exact path.next i j edge
      · exact False.elim edge
  exact .mk value (fun edge => proper _ _ edge)

def fill (C : H.Coloring Color) (hub : Color) (left right : Fin m → Color)
    (ha : C a ≠ hub) (hb : C b ≠ hub) (hc : C c ≠ hub)
    (hh : ∀ i, C (hat i) = hub)
    (path : PathColours hub (C c) (C a) (fun i => C (free i)) left right) :
    (target H a b c hat free).Coloring Color :=
  fill_general H a b c hat free C hub left right ha hb hc
    (fun i => by simpa only [hh] using path.left_hub i)
    (fun i => by simpa only [hh] using path.right_hub i) path

theorem fill_exterior (C : H.Coloring Color) (hub : Color) (left right : Fin m → Color)
    (ha : C a ≠ hub) (hb : C b ≠ hub) (hc : C c ≠ hub) (hh : ∀ i, C (hat i) = hub)
    (path : PathColours hub (C c) (C a) (fun i => C (free i)) left right) (v : V) :
    fill H a b c hat free C hub left right ha hb hc hh path (.inl v) = C v := rfl

private theorem read_path (C : H.Coloring Color)
    (D : (target H a b c hat free).Coloring Color)
    (same : ∀ v, D (.inl v) = C v) :
    PathColours (D (.inr none)) (C c) (C a) (fun i => C (free i))
      (fun i => D (.inr (some (i,false)))) (fun i => D (.inr (some (i,true)))) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact D.valid (show (target H a b c hat free).Adj (.inr (some (i,false)))
      (.inr none) from True.intro)
  · intro i
    exact D.valid (show (target H a b c hat free).Adj (.inr (some (i,true)))
      (.inr none) from True.intro)
  · intro i
    simpa only [same] using D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,false))) (.inl (free i)) from Or.inr (Or.inl rfl))
  · intro i
    simpa only [same] using D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,true))) (.inl (free i)) from Or.inr (Or.inl rfl))
  · intro i
    exact D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,false))) (.inr (some (i,true))) from Or.inl rfl)
  · intro i hi
    simpa only [same] using D.valid (show (target H a b c hat free).Adj
      (.inl c) (.inr (some (i,false))) from Or.inr (Or.inr ⟨hi,rfl⟩))
  · intro i j hij
    exact D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,true))) (.inr (some (j,false))) from Or.inr hij)
  · intro i hi
    simpa only [same] using D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,true))) (.inl a) from Or.inr (Or.inr ⟨hi,rfl⟩))

/-- Exact direct reconstruction from Winn's alternating-hat source. The
reverse implication allows the new hub to use any of the four colours. -/
theorem reconstruct_iff (positive : 0 < m) (C : H.Coloring Color) (hub : Color)
    (ha : C a ≠ hub) (hb : C b ≠ hub) (hc : C c ≠ hub)
    (hh : ∀ i, C (hat i) = hub) (hq : ∀ i, C (free i) ≠ hub) :
    (∃ D : (target H a b c hat free).Coloring Color, ∀ v, D (.inl v) = C v) ↔
      C c ≠ C a ∨ ∃ i, C (free i) = C a := by
  constructor
  · rintro ⟨D,same⟩
    by_contra bad
    push Not at bad
    obtain ⟨ends,absent⟩ := bad
    let left := fun i => D (.inr (some (i,false)))
    let right := fun i => D (.inr (some (i,true)))
    let newHub := D (.inr none)
    have path := read_path H a b c hat free C D same
    by_cases fixed : newHub = hub
    · have no := (FanDominoRepair.reconstruct_iff positive hub (C c) (C a)
        (fun i => C (free i)) hc ha hq).mp ⟨left,right,by simpa only [← fixed] using path⟩
      exact no.elim (fun h => h ends) (fun ⟨i,hi⟩ => absent i hi)
    · have head : C a ≠ newHub := by
        simpa only [same] using D.valid (show (target H a b c hat free).Adj
          (.inl a) (.inr none) from Or.inl rfl)
      have leftHat (i) : left i ≠ hub := by
        simpa only [left,same,hh] using D.valid (show (target H a b c hat free).Adj
          (.inr (some (i,false))) (.inl (hat i.castSucc)) from Or.inl rfl)
      have rightHat (i) : right i ≠ hub := by
        simpa only [right,same,hh] using D.valid (show (target H a b c hat free).Adj
          (.inr (some (i,true))) (.inl (hat i.succ)) from Or.inl rfl)
      have alternate : PathColours newHub (C a) (C a) (fun _ : Fin m => hub) left right :=
        { path with
          left_blocked := leftHat
          right_blocked := rightHat
          first := by intro i hi; simpa only [ends] using path.first i hi }
      have no := (FanDominoRepair.reconstruct_iff positive newHub (C a) (C a)
        (fun _ : Fin m => hub) head head (fun _ => Ne.symm fixed)).mp ⟨left,right,alternate⟩
      exact no.elim (fun h => h rfl) (fun ⟨_,hi⟩ => ha hi.symm)
  · intro good
    obtain ⟨left,right,path⟩ := FanDominoRepair.reconstruct hub (C c) (C a)
      (fun i => C (free i)) hc good
    exact ⟨fill H a b c hat free C hub left right ha hb hc hh path, fun _ => rfl⟩

/-- Replace the exterior while retaining the same complete boundary
observation. All hidden petal choices come from one original colouring. -/
def transport {W : Type*} (J : SimpleGraph W) (port : V → W)
    (D : (target H a b c hat free).Coloring Color) (C : J.Coloring Color)
    (same : ∀ v, C (port v) = D (.inl v)) :
    (target J (port a) (port b) (port c) (port ∘ hat) (port ∘ free)).Coloring Color := by
  let base : H.Coloring Color := .mk (fun v => D (.inl v)) (fun edge => D.valid edge)
  let hub := D (.inr none)
  let left := fun i => D (.inr (some (i,false)))
  let right := fun i => D (.inr (some (i,true)))
  have baseValue (v : V) : base v = D (.inl v) := rfl
  have path := read_path H a b c hat free base D (fun _ => rfl)
  apply fill_general J (port a) (port b) (port c) (port ∘ hat) (port ∘ free)
    C hub left right
  · rw [same]
    exact D.valid (show (target H a b c hat free).Adj (.inl a) (.inr none) from Or.inl rfl)
  · rw [same]
    exact D.valid (show (target H a b c hat free).Adj (.inl b) (.inr none) from Or.inr (Or.inl rfl))
  · rw [same]
    exact D.valid (show (target H a b c hat free).Adj (.inl c) (.inr none) from Or.inr (Or.inr rfl))
  · intro i
    simp only [Function.comp_apply,same]
    exact D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,false))) (.inl (hat i.castSucc)) from Or.inl rfl)
  · intro i
    simp only [Function.comp_apply,same]
    exact D.valid (show (target H a b c hat free).Adj
      (.inr (some (i,true))) (.inl (hat i.succ)) from Or.inl rfl)
  · simpa only [Function.comp_apply,same,baseValue,hub,left,right] using path

theorem transport_exterior {W : Type*} (J : SimpleGraph W) (port : V → W)
    (D : (target H a b c hat free).Coloring Color) (C : J.Coloring Color)
    (same : ∀ v, C (port v) = D (.inl v)) (w : W) :
    transport H a b c hat free J port D C same (.inl w) = C w := rfl

end FourColor.PairedFanReconstruction
