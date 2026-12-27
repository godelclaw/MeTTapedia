import Mettapedia.Combinatorics.WitnessRigidity.SchurTripleLocal

/-!
# A pair that spans the whole repeated class admits a pure merge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Free.live (h : Free (A*B) s) (hi : i ∈ s) (ne : w i ≠ 0) : ¬Orth w s A B := by
  intro orth
  obtain ⟨x,hx,nz⟩ := h.pick hi
  obtain ⟨m,z⟩ := mem_cut.mp hx
  have zero := orth_iff.mp orth x m
  rw [tally_sum,sum_eq_single_of_mem i hi (fun j hj n => by
    rw [z j (mem_erase.mpr ⟨n,hj⟩),mul_zero])] at zero
  exact mul_ne_zero ne nz zero

theorem Shortest.block (p : Shortest o w A B C D E) (hi : i ≠ o)
    (big : 2 ≤ (Cell A i).card) (f : Free (B*C) (Cell A i)) :
    Block w (Cell A i) B C := by
  have live := f.live (cell_self A i) (p.ne i)
  have yes : (Cell A i).Nonempty := ⟨i,cell_self _ _⟩
  have nz := fun (j : I) (_ : j ∈ Cell A i) => p.ne j
  have orth := (p.split.remove p.a.one).support (Cell A i)
  have low := (p.repeat hi big).1
  rw [f] at low
  have eq := collapse_kernel_eq (A := B*C) yes nz low.ge (fun x hx => by
    simpa only [mul_one] using orth x hx 1 (mul_one_mem p.d.one p.e.one))
  have sub : (collapse w (Cell A i)).ker ≤ B*C := by rw [← eq]; exact cut_le _ _
  refine ⟨yes,nz,sub,live,?_⟩
  obtain ⟨x,hx,y,hy,ne⟩ := live_pair live
  have pair := p.right.split.remove p.a.one
  have cross := (p.right.repeat hi big).1
  have l := left_sub p.d.one B
  have r := left_sub p.e.one C
  exact factors_of_minor ne (fun _ hu _ hv =>
    pair.minor cross.ge (l hx) (r hy) ne (l hu) (r hv))

theorem Shortest.no_full_triple (p : Shortest o w A B C D E) (hi : i ≠ o)
    (three : (Cell A i).card = 3) : ¬Free (B*C) (Cell A i) := by
  intro f
  have sub := p.a.cell hi
  have small : (Cell A i).card + 10 ≤ (Ordinary o).card := by rw [three,p.ordinary]
  have b := p.swap.shape.retained sub small
  have c := p.left.swap.shape.retained sub small
  have cmp := (p.block hi (by omega) f).bound p.b.full p.c.full p.rotate.pair_connected
    (disjoint_compl_right (a := Cell A i))
  rw [p.rotate.pair_rank,three] at cmp
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
