import Mettapedia.Combinatorics.WitnessRigidity.CubicTestModel

/-!
# Permuting factors and enlarging an available menu
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

variable {M : List (Probe I)}

theorem Form.permute (q : L.Perm M) (h : Form L f) : Form M f := by
  induction q generalizing f with
  | nil => exact h
  | cons a q ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    exact ⟨x,y,hx,ih hy,rfl⟩
  | swap a b l =>
    obtain ⟨x,_,hx,⟨y,z,hy,hz,rfl⟩,rfl⟩ := h
    exact ⟨y,x*z,hy,⟨x,z,hx,hz,rfl⟩,mul_left_comm _ _ _⟩
  | trans p q hp hq => exact hq (hp h)

theorem Exact.permute (e : Exact s w L) (q : L.Perm M) : Exact s w M :=
  fun _ h => e _ (h.permute q.symm)

theorem Costs.permute (e : Costs s L) (q : L.Perm M) : Costs s M :=
  e.imp fun _ h => h.permute q

theorem Costs.swap (e : Costs s (a :: b :: L)) : Costs s (b :: a :: L) :=
  e.permute (.swap _ _ _)

theorem Costs.left (e : Costs s (a :: b :: c :: L)) : Costs s (a :: c :: b :: L) :=
  e.permute (.cons _ (.swap _ _ _))

theorem Costs.right (e : Costs s (a :: b :: c :: d :: L)) : Costs s (a :: b :: d :: c :: L) :=
  e.permute (.cons _ (.cons _ (.swap _ _ _)))

theorem Costs.nonempty (e : Costs s L) : s.Nonempty := e.choose_spec.nonempty

theorem Costs.more (e : Costs s L) (inc : s ⊆ t) : Costs t L := by
  obtain ⟨w,h⟩ := e
  refine ⟨fun i => if i ∈ s then w i else 0,?_⟩
  intro f hf
  rw [← h f hf]
  have sub : s = t.filter (· ∈ s) := by
    ext i
    exact (mem_filter.trans (and_iff_right_of_imp (fun h => inc h))).symm
  conv_rhs => rw [sub,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases m : i ∈ s <;> simp [m]

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
