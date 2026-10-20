import MettapediaFourColor.WheelHatReading
import MettapediaFourColor.InducedFiveCycleFilling
import MettapediaFourColor.ExceptionalCoreInduced

/-!
# The actual degree pattern supplies independent contracted hats

Mark positions at which adjacent pentagon pairs start. A petal has degree
five precisely when a pair starts there or immediately before it; all other
petals have degree six. Retain the hat at every unmarked edge of the petal
cycle. These actual hats are independent in the native minimal facial dual.

An alleged extra hat edge makes an induced five-cycle through the hub and
two nonadjacent petals. The proved native filling theorem supplies a common
degree-five petal. Two retained hats cannot meet such a petal, by the degree
profile. The argument is uniform in the hub degree and the marked positions.
Pair disjointness and evenness are needed later for colouring reconstruction,
not for this geometric independence theorem.
-/

namespace FourColor.EvenWheelIndependentHats

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SimpleGraph
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance (n : ℕ) : NeZero (n + 5) := ⟨by omega⟩

private theorem add_small_ne {n : ℕ} (i : Index n) (a b : ℕ)
    (ha : a < n + 5) (hb : b < n + 5) (different : a ≠ b) :
    i + (Nat.cast a : Index n) ≠ i + (Nat.cast b : Index n) := by
  intro eq
  have constants := congrArg Fin.val (add_left_cancel eq)
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at constants
  exact different constants

private theorem two_apart {n : ℕ} (i : Index n) :
    i ≠ (i + 1) + 1 ∧ ¬ ((i + 1) + 1 = i + 1 ∨ i = ((i + 1) + 1) + 1) := by
  constructor
  · intro eq
    apply add_small_ne i 0 2 (by omega) (by omega) (by omega)
    convert eq using 1 <;> ring
  · rintro (eq | eq)
    · apply add_small_ne i 2 1 (by omega) (by omega) (by omega)
      convert eq using 1 <;> ring
    · apply add_small_ne i 0 3 (by omega) (by omega) (by omega)
      convert eq using 1 <;> ring

/-- Distinct oriented edges of a cycle of length at least five have a
nonadjacent pair of endpoints, one on each edge. -/
private theorem nonadjacent_ends {n : ℕ} (i j : Index n) (different : i ≠ j) :
    ∃ a b : Index n, (a = i ∨ a = i + 1) ∧ (b = j ∨ b = j + 1) ∧
      a ≠ b ∧ ¬ (b = a + 1 ∨ a = b + 1) := by
  by_cases forward : j = i + 1
  · refine ⟨i, j + 1, Or.inl rfl, Or.inr rfl, ?_⟩
    simpa only [forward] using two_apart i
  by_cases backward : i = j + 1
  · refine ⟨i + 1, j, Or.inr rfl, Or.inl rfl, ?_⟩
    simpa only [backward, ne_comm, or_comm] using two_apart j
  exact ⟨i, j, Or.inl rfl, Or.inl rfl, different, by tauto⟩

private theorem endpoint_exclusion {n : ℕ} {a b j : Index n}
    (different : a ≠ b) (apart : ¬ (b = a + 1 ∨ a = b + 1))
    (member : b = j ∨ b = j + 1) : ¬ (a = j ∨ a = j + 1) := by
  rintro (h | h) <;> rcases member with k | k
  · exact different (h.trans k.symm)
  · exact apart (Or.inl (by rw [h, k]))
  · exact apart (Or.inr (by rw [h, k]))
  · exact different (h.trans k.symm)

private def induced_five {W : Type*} (H : SimpleGraph W) (h a x y b : W)
    (different : h ≠ a ∧ h ≠ x ∧ h ≠ y ∧ h ≠ b ∧ a ≠ x ∧ a ≠ y ∧
      a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b)
    (edges : H.Adj h a ∧ H.Adj a x ∧ H.Adj x y ∧ H.Adj y b ∧ H.Adj b h)
    (nonedges : ¬ H.Adj h x ∧ ¬ H.Adj h y ∧ ¬ H.Adj a y ∧
      ¬ H.Adj a b ∧ ¬ H.Adj x b) : cycleGraph 5 ↪g H := by
  classical
  rcases different with ⟨ha, hx, hy, hb, ax, ay, ab, xy, xb, yb⟩
  rcases edges with ⟨eha, eax, exy, eyb, ebh⟩
  rcases nonedges with ⟨nhx, nhy, nay, nab, nxb⟩
  let vertex : Fin 5 → W := ![h, a, x, y, b]
  exact
    { toFun := vertex
      inj' := by
        intro u v eq
        fin_cases u <;> fin_cases v <;> simp_all [vertex]
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;>
          simp_all [vertex, cycleGraph_adj, adj_comm] <;> decide +kernel }

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))

abbrev petal := EvenWheelBoundaryReading.petal (rotation original minimal) d (n := n)

variable (profile : ∀ i : Index n, (graph original minimal).degree
  (petal original minimal d i) = if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

include profile in
theorem room (i : Index n) : 5 ≤ (graph original minimal).degree (petal original minimal d i) := by
  rw [profile]
  split <;> omega

abbrev hat := WheelHatReading.hat (rotation original minimal) d
  (MinimalExceptionalEmbedding.cyclic original minimal) degree
  (MinimalExceptionalEmbedding.triangular original minimal) (room original minimal d pairs profile)

theorem petal_hat_iff (k i : Index n) :
    (graph original minimal).Adj (petal original minimal d k)
      (hat original minimal d degree pairs profile i) ↔ k = i ∨ k = i + 1 :=
  WheelHatReading.petal_hat_iff _ d (MinimalExceptionalEmbedding.cyclic original minimal)
    degree (MinimalExceptionalEmbedding.triangular original minimal) _
    (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal)
    (fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord original minimal) k i

/-- A degree-five petal cannot meet two distinct retained hats. -/
theorem shared_petal_not_five (i j : Index n) (kept_i : i ∉ pairs) (kept_j : j ∉ pairs)
    (different : i ≠ j) (k : Index n)
    (left : (graph original minimal).Adj (petal original minimal d k)
      (hat original minimal d degree pairs profile i))
    (right : (graph original minimal).Adj (petal original minimal d k)
      (hat original minimal d degree pairs profile j)) :
    (graph original minimal).degree (petal original minimal d k) ≠ 5 := by
  intro five
  have pi := (petal_hat_iff original minimal d degree pairs profile k i).mp left
  have pj := (petal_hat_iff original minimal d degree pairs profile k j).mp right
  have low : k ∈ pairs ∨ k - 1 ∈ pairs := by
    by_contra no
    have eq := profile k
    rw [ite_eq_right no, five] at eq
    omega
  rcases low with first | second
  · have hi : k = i + 1 := pi.resolve_left (fun eq => kept_i (eq ▸ first))
    have hj : k = j + 1 := pj.resolve_left (fun eq => kept_j (eq ▸ first))
    exact different (add_right_cancel (hi.symm.trans hj))
  · have hi : k = i := pi.resolve_right (fun eq => by
      have before : k - 1 = i := by rw [eq]; exact add_sub_cancel_right i 1
      exact kept_i (before ▸ second))
    have hj : k = j := pj.resolve_right (fun eq => by
      have before : k - 1 = j := by rw [eq]; exact add_sub_cancel_right j 1
      exact kept_j (before ▸ second))
    exact different (hi.symm.trans hj)

/-- The degree profile and native five-cycle theorem exclude all extra
edges among retained hats, at every hub degree at least five. -/
theorem independent (i j : Index n) (kept_i : i ∉ pairs) (kept_j : j ∉ pairs) :
    ¬ (graph original minimal).Adj (hat original minimal d degree pairs profile i)
      (hat original minimal d degree pairs profile j) := by
  intro edge
  let R := rotation original minimal
  let cyc := MinimalExceptionalEmbedding.cyclic original minimal
  let tri := MinimalExceptionalEmbedding.triangular original minimal
  have facial := fun a b c => MinimalExceptionalEmbedding.triangle_facial original minimal
    (a := a) (b := b) (c := c)
  have chord := fun a b c e => ExceptionalCoreInduced.four_cycle_chord original minimal
    (a := a) (b := b) (c := c) (d := e)
  have distinct : i ≠ j := fun eq => by
    rw [eq] at edge
    exact (graph original minimal).irrefl edge
  obtain ⟨a, b, member_a, member_b, ab, apart⟩ := nonadjacent_ends i j distinct
  have a_out := endpoint_exclusion ab apart member_b
  have b_out := endpoint_exclusion ab.symm (fun h => apart (Or.symm h)) member_a
  let pa := petal original minimal d a
  let pb := petal original minimal d b
  let x := hat original minimal d degree pairs profile i
  let y := hat original minimal d degree pairs profile j
  have xy : (graph original minimal).Adj x y := edge
  have hpa : (graph original minimal).Adj d.fst pa :=
    EvenWheelBoundaryReading.petal_adjacent R d a
  have hpb : (graph original minimal).Adj d.fst pb :=
    EvenWheelBoundaryReading.petal_adjacent R d b
  have pax : (graph original minimal).Adj pa x :=
    (petal_hat_iff original minimal d degree pairs profile a i).mpr member_a
  have pby : (graph original minimal).Adj pb y :=
    (petal_hat_iff original minimal d degree pairs profile b j).mpr member_b
  have nxy : x ≠ y := (WheelHatReading.hat_injective R d cyc degree tri _
    facial chord).ne distinct
  have nhx : ¬ (graph original minimal).Adj d.fst x :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri _ facial i
  have nhy : ¬ (graph original minimal).Adj d.fst y :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri _ facial j
  have napy : ¬ (graph original minimal).Adj pa y := fun h => a_out
    ((petal_hat_iff original minimal d degree pairs profile a j).mp h)
  have nbpx : ¬ (graph original minimal).Adj pb x := fun h => b_out
    ((petal_hat_iff original minimal d degree pairs profile b i).mp h)
  have napb : ¬ (graph original minimal).Adj pa pb := fun h => apart
    ((EvenWheelBoundaryReading.petal_edge_iff R d cyc degree tri facial a b).mp h)
  have nxh : x ≠ d.fst := WheelHatReading.hat_ne_hub R d cyc degree tri _ i
  have nyh : y ≠ d.fst := WheelHatReading.hat_ne_hub R d cyc degree tri _ j
  have nxa : x ≠ pa := WheelHatReading.hat_ne_petal R d cyc degree tri _ facial i a
  have nxb : x ≠ pb := WheelHatReading.hat_ne_petal R d cyc degree tri _ facial i b
  have nya : y ≠ pa := WheelHatReading.hat_ne_petal R d cyc degree tri _ facial j a
  have nyb : y ≠ pb := WheelHatReading.hat_ne_petal R d cyc degree tri _ facial j b
  have npab : pa ≠ pb := (EvenWheelBoundaryReading.petal_injective R d cyc degree).ne ab
  let cycle := induced_five (graph original minimal) d.fst pa x y pb
    ⟨hpa.ne, nxh.symm, nyh.symm, hpb.ne, nxa.symm, nya.symm, npab, nxy, nxb, nyb⟩
    ⟨hpa, pax, xy, pby.symm, hpb.symm⟩
    ⟨nhx, nhy, napy, napb, fun h => nbpx h.symm⟩
  obtain ⟨f, five, all⟩ := InducedFiveCycleFilling.common_neighbor original minimal cycle
  have to_hub : (graph original minimal).Adj d.fst f := (all 0).symm
  obtain ⟨k, hk⟩ := WheelNeighborhood.covers R d cyc degree to_hub
  have left : (graph original minimal).Adj (petal original minimal d k) x := by
    have edge := all 2
    change (graph original minimal).Adj f x at edge
    change (graph original minimal).Adj (WheelNeighborhood.neighbor R d k) x
    rw [hk]
    exact edge
  have right : (graph original minimal).Adj (petal original minimal d k) y := by
    have edge := all 3
    change (graph original minimal).Adj f y at edge
    change (graph original minimal).Adj (WheelNeighborhood.neighbor R d k) y
    rw [hk]
    exact edge
  apply shared_petal_not_five original minimal d degree pairs profile i j kept_i kept_j
    distinct k left right
  change (graph original minimal).degree (WheelNeighborhood.neighbor R d k) = 5
  rw [hk]
  exact five

/-- The retained set contains the actual shared hat vertices, with their
native identities preserved. -/
def retained : Set (OrbitFace original.toRotationSystem) :=
  {v | ∃ i : Index n, i ∉ pairs ∧ hat original minimal d degree pairs profile i = v}

/-- This is the independence guard required by joint reconstruction,
expressed on actual vertices rather than merely on their indices. -/
theorem retained_independent : ∀ u ∈ retained original minimal d degree pairs profile,
    ∀ v ∈ retained original minimal d degree pairs profile,
      ¬ (graph original minimal).Adj u v := by
  rintro u ⟨i, hi, rfl⟩ v ⟨j, hj, rfl⟩
  exact independent original minimal d degree pairs profile i j hi hj

end
end FourColor.EvenWheelIndependentHats
