import MettapediaFourColor.LocalPortPlateEliminate

/-!
# Restricting entrance to a chart by an actual partial colouring

Two different uses of the same colour elimination matter. On exit,
decoding a bit must produce all the colours that are needed to fill
the chart. On entry, every actual partial colouring must set its bit.
The two lists of cells may be different. The entry colours witness
permission to start only. Exchanges need not preserve them.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate.Pick
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {r k : ℕ}

/-- On entry we may only inspect a colour after recording it. -/
def ready (taken : List ℕ) : List (Pick r) → Bool
  | [] => true
  | a :: l => (a.prior.all fun i => decide (i ∈ taken)) && ready (a.cell :: taken) l

theorem rename {l : List (Pick r)} {w : Word r} (h : Fills l w)
    (f : Ink → Ink) (inj : Function.Injective f) : Fills l (f ∘ w) := by
  obtain ⟨p, ok⟩ := h
  exact ⟨f ∘ p, fun a ha =>
    ⟨fun i hi eq => (ok a ha).1 i hi (inj eq), fun j hj eq => (ok a ha).2 j hj (inj eq)⟩⟩

variable [NeZero k]

/-- Replay the given common witness, including any repeated reads. -/
theorem write_mask {w : Word (k + 1)} (hw : Fixed.Anchored w) (ok : Proper w)
    {l : List (Pick (k + 1))} {q : ℕ → Ink} (h : Holds l w q)
    {taken : List ℕ} (read : ready taken l) (p : ℕ → Ink)
    (old : ∀ i ∈ taken, p i = q i) : Seen (mask l p) w := by
  induction l generalizing taken p with
  | nil => simp [mask, Seen, Ternary.read_full]
  | cons a l ih =>
    simp only [ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at read
    have now := h a List.mem_cons_self
    simp only [mask, seen_some, List.mem_filter, List.all_eq_true, decide_eq_true_eq,
      seen_and, seen_away, seen_mark hw ok]
    refine ⟨q a.cell, ⟨contains _, ?_⟩, ?_, ?_⟩
    · intro i hi
      rw [old i (read.1 i hi)]
      exact now.1 i hi
    · rintro ⟨j,hj,e⟩
      exact now.2 j hj e.symm
    · apply ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) read.2
      intro i hi
      split
      · exact congrArg q ‹i = a.cell›.symm
      exact old i ((List.mem_cons.mp hi).resolve_left ‹i ≠ a.cell›)

theorem solve_from (entry exit : List (Pick (k + 1))) (valid : ready [] entry)
    (save : fresh exit) (passes : List ℕ)
    (test : Ternary.check k (Ternary.away k (mask entry (fun _ => 0)) |||
      sweep k (mask exit (fun _ => 0)) passes) = 0) :
    ∀ w, Proper w → Fills entry w → Reaches (Fills exit) w := by
  intro w ok start W _ H z ring p hp h
  let f := Moment.fix (w 0) (w (Fin.last k))
  let t := f ∘ w
  have good : Proper t := fun i e => ok i (Moment.fix_inj _ _ e)
  have last : w 0 ≠ w (Fin.last k) := by
    simpa only [Fin.last_add_one,ne_comm] using ok (Fin.last k)
  have hw : Fixed.Anchored t := ⟨Moment.fix_first _ _, Moment.fix_next last⟩
  obtain ⟨q, field⟩ := rename start f (Moment.fix_inj _ _)
  have init := write_mask hw good field valid (fun _ => 0) (by simp)
  have yes : Seen (sweep k (mask exit (fun _ => 0)) passes) t := by
    by_contra no
    have contra : Seen (Ternary.check k (Ternary.away k (mask entry (fun _ => 0)) |||
        sweep k (mask exit (fun _ => 0)) passes)) t :=
      (seen_away t _).mpr (fun s => ((seen_or t _ _).mp s).elim (last_free hw good) (fun d =>
        ((seen_or t _ _).mp d).elim (fun b => ((seen_away t _).mp b) init) no))
    rw [test] at contra
    simp [Seen,Ternary.Read] at contra
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have field' : (f ∘ p) ∘ z = t := congrArg (f ∘ ·) h
  obtain ⟨b,path,u⟩ := sweep_sound passes (sound exit save) t hw good yes ring _
    (Vertex.route_proper hp r) field'
  exact ⟨b,r.trans path,u⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate.Pick
