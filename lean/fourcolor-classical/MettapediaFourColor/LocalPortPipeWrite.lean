import MettapediaFourColor.LocalPortPipeRead

/-!
# From polygon equations to four free ends

Interior vertices impose the same equation in both descriptions.
At the two missing vertices it is the sum of the two arms that
determines the unique possible repair.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ} {u : Node n} {f : Field n} {p : Paint n}

theorem Legal.at_node (h : Legal f) (i : Interior (P 0) (T 0) u) :
    (∑ e ∈ (graph n).incidenceFinset u, write f e) = 0 ∧
    ∀ e ∈ (graph n).incidenceFinset u, write f e ≠ 0 := by
  obtain ⟨s,rfl⟩ := cover i
  have b := (legal_iff f).mp h s
  constructor
  · rw [(triple s).sum,write_edge,write_edge,write_edge]
    exact b.sum
  intro e m
  rw [(triple s).full] at m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> rw [write_edge]
  · exact b.live
  · exact b.back
  exact b.next

theorem Legal.opened (h : Legal f) : Opened (graph n) (P 0) (T 0) (write f) := by
  refine ⟨cut n,?_,?_⟩
  · intro i j ij
    refine ⟨fun z => ?_,fun e => by rw [e]; exact write_gap f⟩
    by_contra v
    rcases one_end ij v with m|m
    · exact (h.at_node m).2 _ (occurs.mpr ⟨ij,Sym2.mem_mk_left _ _⟩) z
    exact (h.at_node m).2 _ (occurs.mpr ⟨ij,Sym2.mem_mk_right _ _⟩) z
  intro i hi j k l ij ik il jk jl kl
  rw [← (neighbours ij ik il jk jl kl).sum]
  exact (h.at_node hi).1

def repair (f : Field n) : Paint n := fun e =>
  if e = gap n then f.pent 0 + f.pent 4 else write f e

theorem repair_edge (f : Field n) (k : Index n) : repair f (name k) = f.get k := by
  rw [repair,ite_eq_right (separate k),write_edge]

theorem Legal.repaired (h : Legal f) (u : Node n) :
    ∑ e ∈ (graph n).incidenceFinset u, repair f e = 0 := by
  by_cases a : u = P 0
  · subst u
    rw [(inner_end n).sum,repair_edge,repair_edge]
    change repair f (gap n) + (f.pent 0 + f.pent 4) = 0
    simp [repair]
  by_cases b : u = T 0
  · subst u
    rw [(outer_end n).sum,repair_edge,repair_edge]
    change repair f (gap n) + (f.turn 0 + f.turn 10) = 0
    simp [repair,h.arm_sum]
  obtain ⟨s,rfl⟩ := cover ⟨a,b⟩
  rw [(triple s).sum,repair_edge,repair_edge,repair_edge]
  exact ((legal_iff f).mp h s).sum

theorem Legal.live (h : Legal f) (e : Exit f) (i j : Node n) (ij : (graph n).Adj i j) :
    repair f s(i,j) ≠ 0 := by
  unfold repair
  split
  · exact fun z => e.1 ((ink_zero _ _).mp z)
  next b => exact mt ((h.opened.zero i j ij).mp) b

theorem entry_single (n : ℕ) (t : Column) :
    Single (graph n) (P 0) (T 0) (write (start n t)) := by
  have h := start_legal n t
  refine ⟨cut n,h.opened.zero,?_⟩
  intro i j k l ij ik il jk jl kl
  have z : repair (start n t) = write (start n t) := by
    funext r
    unfold repair
    split
    next e =>
      rw [e,write_gap]
      exact ink_twice blue
    rfl
  rw [← (neighbours ij ik il jk jl kl).sum,← z]
  exact h.repaired _

end
end FourColor.Augment.Local.Port.Pipe
