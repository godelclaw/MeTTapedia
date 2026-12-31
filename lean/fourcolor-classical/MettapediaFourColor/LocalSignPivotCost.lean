import MettapediaFourColor.LocalSignPivot

/-!
# The parity of a simultaneous switch determines how its two ends meet
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {x y : V → Trit}

omit [DecidableEq V] in
theorem phase_count (cub : ∀ i, G.degree i = 3) (z : V → Trit) :
    phase G z = 3 • ∑ i, digit (z i) := by
  classical
  unfold phase
  rw [← sum_fiberwise univ (fun d : G.Dart => d.fst),Finset.smul_sum]
  refine sum_congr rfl fun v _ => ?_
  have card : #{d : G.Dart | d.fst = v} = 3 :=
    (G.dart_fst_fiber_card_eq_degree v).trans
      ((SimpleGraph.degree_instance_independent v _ _).trans (cub v))
  rw [← card,← Finset.sum_const]
  exact sum_congr rfl fun d t => by rw [(mem_filter.mp t).2]

theorem times_three : ∀ u : Quarter, 3 • u = 0 ↔ u = 0 := by decide +kernel

omit [DecidableEq V] in
include g in
theorem to_sites (h : phase G x = 0) : ∑ i, digit (x i) = 0 := by
  rw [phase_count (G := G) (fun i => (degree_instance_independent i _ _).trans (g.cubic i)),
    times_three] at h
  exact h

def changed (x y : V → Trit) : Finset V := {i | x i ≠ 0 ∧ y i ≠ 0}

theorem point : ∀ a b : Trit, (a ≠ 0 → b = 0 ∨ b = a) →
    digit (a + b) = digit a + (if a ≠ 0 ∧ b ≠ 0 then 2 else 0) +
      (if a = 0 then digit b else 0) := by decide +kernel

omit [DecidableEq V] in
theorem total_change (p : Pivot x y) (tips : only x i j) (n : i ≠ j) :
    (∑ v, digit ((x + y) v)) = (∑ v, digit (x v)) +
      (changed x y).card • (2 : Quarter) + (digit (y i) + digit (y j)) := by
  classical
  have slice : {v ∈ (univ : Finset V) | x v = 0} = ({i,j} : Finset V) := by ext v; simp [tips v]
  simp_rw [Pi.add_apply,fun v => point _ _ (p v)]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,slice,sum_pair n,Finset.sum_const]
  rfl

omit [DecidableEq V] in
include g in
theorem pivot_law (c : Coherent A) (h : A.image x) (k : A.image y)
    (e : G.Adj i j) (tips : only x i j) (p : Pivot x y) :
    (changed x y).card • (2 : Quarter) + (digit (y i) + digit (y j)) = 0 := by
  have done : phase G (x + y) = 0 := by
    rcases pivot_options g h k tips p with ⟨a,_⟩|b
    · exact opened_zero g c (add h k) e a
    exact complete_zero g c (add h k) b
  have b := to_sites g done
  rw [total_change p tips e.ne,to_sites g (opened_zero g c h e tips),zero_add] at b
  exact b

private theorem residue (m : ℕ) (u v : Trit)
    (eq : m • (2 : Quarter) + (digit u + digit v) = 0) :
    Odd m ↔ u = v ∧ u ≠ 0 := by
  have twice : (2 : Quarter) + 2 = 0 := by decide +kernel
  rcases Nat.even_or_odd m with even|odd
  · have ev : ∀ u v : Trit, digit u + digit v = 0 → ¬ (u = v ∧ u ≠ 0) :=
      by decide +kernel
    rw [iff_of_false (Nat.not_odd_iff_even.mpr even)]
    obtain ⟨n,rfl⟩ := even
    rw [add_smul,← smul_add,twice,smul_zero,zero_add] at eq
    exact ev _ _ eq
  have od : ∀ u v : Trit, 2 + (digit u + digit v) = 0 → u = v ∧ u ≠ 0 :=
    by decide +kernel
  apply iff_of_true odd
  obtain ⟨n,rfl⟩ := odd
  rw [two_mul,add_smul,add_smul,← smul_add,twice,smul_zero,zero_add,one_smul] at eq
  exact od _ _ eq

omit [DecidableEq V] in
include g in
theorem odd_iff (c : Coherent A) (h : A.image x) (k : A.image y)
    (e : G.Adj i j) (tips : only x i j) (p : Pivot x y) :
    Odd (changed x y).card ↔ y i = y j ∧ y i ≠ 0 :=
  residue _ _ _ (pivot_law g c h k e tips p)

omit [DecidableEq V] in
include g in
/-- Neither endpoint is tested. -/
theorem finish_by_parity (c : Coherent A) (h : A.image x) (k : A.image y)
    (e : G.Adj i j) (tips : only x i j) (p : Pivot x y)
    (odd : Odd (changed x y).card) : (∀ v, (x + y) v ≠ 0) ∧ TaitColorable G :=
  finish_at_either g h k tips p (.inl (((odd_iff g c h k e tips p).mp odd).2))

end
end FourColor.Augment.Local.Sign
