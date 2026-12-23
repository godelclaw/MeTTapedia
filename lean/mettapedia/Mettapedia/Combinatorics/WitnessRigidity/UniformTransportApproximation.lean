import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportAverage
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportOrdering
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportSharp

/-!
# Dimension-free approximation by small uniform populations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ} {c d e : X → Y → ℝ} {K R : ℝ}

theorem Tested.response (h : Tested c d e m K) (hm : 0 < m) (he : Swing e R)
    (B : Block X Y) :
    Respond c d e (K+R/m) (mark (rows B.a)) (mark (cols B.a)) (mark B.a) (mark B.b) := by
  obtain ⟨σ,hσ⟩ := B.ordering
  obtain ⟨π,hπ,hh⟩ := h.aggregate hm he (fun z : B.a => z.val.1) (fun z : B.a => z.val.2) σ
  rw [B.tallies.1,B.tallies.2] at hπ
  refine ⟨π,hπ,?_⟩
  rw [mark_sum,B.left.1,cost_mark,cost_mark,← sum_attach B.a (fun z => d z.1 z.2)]
  rw [hσ e,Fintype.card_coe] at hh
  exact hh

variable {p : X → ℝ} {q : Y → ℝ}

theorem Tested.bound (h : Tested c d e m K) (hm : 0 < m) (he : Swing e R)
    (hp : Law p) (hq : Law q) : excess c d e p q ≤ K + R/m := by
  obtain ⟨π,hπ,h₁⟩ := attained hp hq d
  obtain ⟨ρ,hρ,h₂⟩ := attained hp hq e
  obtain ⟨z,hz,hc⟩ := respond hπ hρ (fun B _ _ => h.response hm he B)
  rw [hp.total,h₁,h₂] at hc
  unfold excess
  linarith [value_le hp hq hz c]

omit [Fintype X] [Fintype Y] in
theorem UnitPrice.swing (h : UnitPrice e) : Swing e 1 := by
  intro x x' y
  linarith [(h x y).2,(h x' y).1]

theorem small_witness (hp : Law p) (hq : Law q) (hm : 0 < m) (he : Swing e R)
    (c d : X → Y → ℝ) :
    ∃ (s : Finset X) (t : Finset Y), s.Nonempty ∧ s.card = t.card ∧ s.card ≤ m ∧
      excess c d e p q ≤ excess c d e (uniform s) (uniform t) + R/m := by
  obtain ⟨u,_,v,_,hu,hv,_⟩ := uniform_witness hp hq c d e
  obtain ⟨y,_⟩ := card_pos.mp (hv ▸ card_pos.mpr hu : 0 < v.card)
  obtain ⟨x,_⟩ := hu
  let S := univ.filter (fun z : Finset X × Finset Y =>
    z.1.Nonempty ∧ z.1.card = z.2.card ∧ z.1.card ≤ m)
  have hn : S.Nonempty := ⟨({x},{y}),by simp [S]; exact hm⟩
  obtain ⟨⟨s,t⟩,hs,hh⟩ := exists_max_image S
    (fun z => excess c d e (uniform z.1) (uniform z.2)) hn
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hs).2
  have ht : Tested c d e m (excess c d e (uniform s) (uniform t)) :=
    fun a b ha hb h' => hh (a,b) (mem_filter.mpr ⟨mem_univ _,ha,hb,h'⟩)
  exact ⟨s,t,h₁,h₂,h₃,ht.bound hm he hp hq⟩

end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
