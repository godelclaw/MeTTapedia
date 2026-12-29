import MettapediaFourColor.LocalPortRaySpoke

/-! # Charging the exceptions to vertices of induced degree two -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

def stalled (G : SimpleGraph W) (s : Finset W) :=
  s.filter (fun p => ∀ q ∈ s, G.Adj p q → (spokesIn G s q).card < 2)

omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
theorem total_twos (G : SimpleGraph W) (s : Finset W) :
    ∑ p ∈ s, (spokesIn G (twos G s) p).card = 2 * (twos G s).card := by
  have a (p : W) : (spokesIn G (twos G s) p).card =
      ∑ q ∈ twos G s, if G.Adj q p then 1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact congrArg Finset.card (Finset.filter_congr (fun _ _ => G.adj_comm _ _))
  simp_rw [a]
  rw [Finset.sum_comm]
  have c (q) (m : q ∈ twos G s) :
      (∑ p ∈ s, if G.Adj q p then 1 else 0) = (2:ℕ) := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (mem_twos.mp m).2
  rw [Finset.sum_congr rfl c,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem no_stall (k : Together G s) (sub : s ⊆ Fives G) (many : 6 < s.card) :
    stalled G s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p v
  obtain ⟨m,l⟩ := Finset.mem_filter.mp v
  have b : spokesIn G s p ⊆ G.neighborFinset p :=
    fun z a => (G.mem_neighborFinset _ _).mpr (mem_spokesIn.mp a).2
  have x := Finset.card_le_card b
  rw [card_neighborFinset_eq_degree,(Finset.mem_filter.mp (sub m)).2] at x
  obtain ⟨q,u,y,w⟩ := neighbour k many m x
  exact not_lt.mpr w (l _ u y)

variable (sub : s ⊆ Fives G) (closed : Closed G s) (clear : Clear R s)
include geo sub closed clear
theorem charge :
    deficit G s ≤ 2 * ((Fives G \ s).card + (stalled G s).card + (twos G s).card) := by
  let f (p : W) := 2 - (places G s p).card
  have a : ∑ p ∈ Fives G \ s, f p ≤ 2 * (Fives G \ s).card := by
    rw [Nat.mul_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    exact fun _ _ => Nat.sub_le 2 _
  let stop (p : W) := ∀ q ∈ s, G.Adj p q → (spokesIn G s q).card < 2
  have u (p) (m : p ∈ s) :
      f p ≤ (if stop p then 2 else 0) + (spokesIn G (twos G s) p).card := by
    split
    · exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    next h =>
      unfold stop at h
      push Not at h
      obtain ⟨q,u,v,w⟩ := h
      rw [zero_add]
      exact shortage geo sub closed clear m u v w
  have b := Finset.sum_le_sum (s := s) u
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,total_twos,
    Nat.mul_comm _ 2] at b
  change (∑ p ∈ s, f p) ≤ 2 * (stalled G s).card + _ at b
  change ∑ p ∈ Fives G, f p ≤ _
  rw [← Finset.sum_sdiff sub,add_assoc (Fives G \ s).card,mul_add,mul_add]
  exact Nat.add_le_add a b

theorem forks (e : Euler G)
    (low : (Fives G \ s).card + (stalled G s).card + (twos G s).card < 12) : Row R s := by
  have := charge geo sub closed clear
  exact supply geo e sub (by omega)

theorem component (e : Euler G) (k : Together G s) (few : (Fives G \ s).card < 6)
    (low : (Fives G \ s).card + (twos G s).card < 12) : Row R s := by
  have := fives_of_euler geo e
  have := Finset.card_sdiff_add_card_eq_card sub
  apply forks geo sub closed clear e
  rw [no_stall k sub (by omega),Finset.card_empty,add_zero]
  exact low

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
