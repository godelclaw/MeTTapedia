import Mettapedia.Combinatorics.WitnessRigidity.LiftSeparableBound

/-!
# Spanning sums of one-variable quadratics

The constant and linear terms are arbitrary. Only the span of the
square coefficients matters. The result includes a baseline with
one sum of squares per pair of input sites.
-/

open Finset Function
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I K Z Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y] [AddCommGroup Z]
  [Module F Z] {q : Point I Z → Y} {h : Vec I → Z} {d : I → Bool → Z}

def shiftSystem (q : Point I Z → Y) (c : Z) (p : Point I Z) := q (p + vertical I Z c)

omit [Module F Y] in
theorem Solves.translate (s : Solves q h d) (c : Z) :
    Solves (shiftSystem q c) (fun x => h x - c) d := by
  have move (x y z) : shiftSystem q c (x,y,z) = q (x,y,z+c) := by
    simp [shiftSystem,vertical,Prod.mk_add_mk]
  constructor
  · have e (u v) : polar (shiftSystem q c) u v = polar q u v := by
      have inc (x : Point I Z) : shiftSystem q c x =
          q x + q (vertical I Z c) - q 0 + polar q x (vertical I Z c) := by
        unfold shiftSystem polar
        abel
      conv_lhs => unfold polar; rw [inc,inc,inc,inc,s.quad.left]
      rw [show polar q 0 (vertical I Z c) = 0 by simp [polar]]
      unfold polar
      abel
    intro u v w
    rw [e,e,e,s.quad]
  · intro x y
    rw [← s.exact]
    constructor
    · rintro ⟨z,t⟩
      exact ⟨z+c,(move ..).symm.trans t⟩
    rintro ⟨z,t⟩
    exact ⟨z-c,by rw [move,sub_add_cancel,t]⟩
  · intro x
    rw [move,sub_add_cancel,s.base]
  intro x i hi
  obtain ⟨t,ht⟩ := s.unit x i hi
  refine ⟨t,?_⟩
  rw [move,show h x - c + d i t + c = h x + d i t by abel,ht]

variable [Fintype I]

def bySite (a b : I → Z) (x : Vec I) : Z := ∑ i, (x i • a i + x i ^ 2 • b i)

theorem bySite_single (a b : I → Z) (i : I) (t : F) :
    bySite a b (Pi.single i t) = t • a i + t^2 • b i := by
  unfold bySite
  rw [sum_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  simp

theorem bySite_separable (a b : I → Z) (i : I) : SeparableAt (bySite a b) i := by
  intro x t
  rw [bySite_single]
  unfold bySite
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j =>
    update x i 0 j • a j + update x i 0 j ^ 2 • b j) (mem_univ i)]
  simp only [update_self,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1,
    update_of_ne (mem_erase.mp hj).1]

theorem bySite_spanning (a b : I → Z) (span : Submodule.span F (Set.range b) = ⊤) :
    Spanning (bySite a b) := by
  apply bend_spans
  apply top_unique
  rw [← span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have e : bend (bySite a b) i = -b i := by
    rw [bend,bySite_single,bySite_single]
    simp
    rw [← twice (b i)]
    abel
  have m := Submodule.subset_span (R := F) (Set.mem_range_self (f := bend (bySite a b)) i)
  rw [e] at m
  simpa using (Submodule.span F (Set.range (bend (bySite a b)))).neg_mem m

theorem Solves.by_site [Nonempty I] [Fintype K] {Q : Point I (Vec K) → Y}
    {D : I → Bool → Vec K} {a b : I → Vec K} {c : Vec K}
    (s : Solves Q (fun x => bySite a b x + c) D)
    (span : Submodule.span F (Set.range b) = ⊤) :
    Fintype.card I < 2 * Fintype.card K := by
  have g : Solves (shiftSystem Q c) (bySite a b) D := by simpa using s.translate c
  exact g.separable (by simp [bySite]) (bySite_spanning a b span) (bySite_separable a b)

end Mettapedia.Combinatorics.WitnessRigidity.Lift
