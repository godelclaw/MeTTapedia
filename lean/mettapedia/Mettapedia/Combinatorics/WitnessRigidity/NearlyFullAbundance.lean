import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullRatio
import Mettapedia.Combinatorics.WitnessRigidity.BranchCountSeparation
import Mathlib.Algebra.Field.ULift

/-!
# Preserving both exponents at every sufficiently large size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

theorem abundance {x z : ℝ} (s : Supply d e a B γ C)
    (hd : 0 < d) (apos : 0 ≤ a) (ag : a < 3/2) (gpos : 0 ≤ γ) (g : γ < 1)
    (cq : 0 ≤ C) (hx : 1 ≤ x) (lt : x^(2*d) < (3/2)^e) (hz : 0 ≤ z) (room : z < 3) :
    ∀ᶠ n : ℕ in atTop, ∃ I : Instance, I.size = n ∧ z^n ≤ (I.graph.count : ℝ) ∧
      Enough.{u} I.graph (x^(2*n)) := by
  obtain ⟨q,lq,uq⟩ := exists_between lt
  obtain ⟨r,m,k,pos,test,balance⟩ := parameters (d := d) (B := B) (C := C) apos ag gpos g uq
  obtain ⟨r',m',pos',test',approx⟩ := request apos ag hz room B
  have hq : 0 ≤ q := (by positivity : 0 ≤ x^(2*d)).trans lq.le
  let L := m'+m+2*k
  obtain ⟨l,hl,family⟩ := s L
  obtain ⟨n₀,big⟩ := eventually_atTop.1 (absorb hd hx lq hl)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨t,ht,sz,cmp⟩ := big (2*n) (by omega)
  obtain ⟨T⟩ := family t ht
  let i := n-d*(t*l)
  have size : (enlarge T i).size = n := (dimension T i).trans (by unfold i; omega)
  have rows := many T i (by unfold L; omega : m' ≤ L) pos' test' hz approx room.le
  rw [size] at rows
  refine ⟨enlarge T i,size,rows,?_⟩
  have good := ratio.{u} T i (by unfold L; omega : m ≤ L)
    (by unfold L; omega : 2*k ≤ L) pos test cq hq balance
  intro K _
  exact ⟨(good K).1,(mul_le_mul_of_nonneg_left cmp (by positivity)).trans (good K).2⟩

theorem loss (I : Instance) {x : ℝ} (hx : 0 ≤ x) (cmp : 3^4 < 12*x^8)
    (high : Enough.{u} I.graph (x^(2*I.size))) :
    I.graph.count < 3^I.size := by
  apply lt_of_le_of_ne (at_most I.sym I.irr)
  intro same
  let K := ULift.{u} ℚ
  exact (ceiling I.sym I.irr same K x hx cmp).not_ge (high K).2

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
