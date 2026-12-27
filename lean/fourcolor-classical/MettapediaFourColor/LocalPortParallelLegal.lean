import MettapediaFourColor.LocalPortParallelRound

/-!
# Reading proper boundaries and routing a whole mask
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def palette := [ink 0, ink 1, ink 2, ink 3]
theorem contains : ∀ a : Ink, a ∈ palette := by decide +kernel

def legal (k : ℕ) [NeZero k] :=
  allOf k (List.finRange k) fun i =>
    away k (someOf palette fun a => cell i a &&& cell (i+1) a)

theorem read_legal (w : Word k) (hw : w 0 = 0) : Read (legal k) w ↔ Proper w := by
  simp only [legal,read_all,List.mem_finRange,forall_const,read_away,read_some,
    contains,true_and,read_and,read_cell w hw,Proper]
  simp [eq_comm]

/-- Mask inclusion is sufficient. No converse about the number of
switches in a shortest route is used. -/
theorem route {P : Word k → Prop} {m : ℕ} (sound : Sound P m) (n)
    (test : legal k &&& away k (grow k m n) = 0) :
    ∀ w, Proper w → Reaches P w := by
  intro w ok W _ H z ring p hp h
  let c := w 0
  let t (i : Fin k) := w i + c
  have good : Proper t := fun i e => ok i (add_right_cancel e)
  have hw : t 0 = 0 := (show ∀ x : Ink, x+x = 0 by decide +kernel) c
  have yes : Read (grow k m n) t := by
    by_contra no
    have contra := (read_and t _ _).mpr
      ⟨(read_legal t hw).mpr good,(read_away t _).mpr no⟩
    rw [test] at contra
    simp [Read] at contra
  have r : Vertex.Route H p (fun v => p v + c) := by
    simpa [Crown.name] using Crown.paint hp 0 c
  have read : (fun v => p v + c) ∘ z = t := by
    funext j
    exact congrArg (· + c) (congrFun h j)
  obtain ⟨q,path,u⟩ := grow_sound sound n t hw yes ring _ (Vertex.route_proper hp r) read
  exact ⟨q,r.trans path,u⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel
