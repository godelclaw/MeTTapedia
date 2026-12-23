import MettapediaFourColor.WheelHatReading
import MettapediaFourColor.WheelGeometricDomain

/-!
# Geometric recognition supplies independent contracted hats

Mark positions at which adjacent pentagon pairs start. A petal has degree
five precisely when a pair starts there or immediately before it; all other
petals have degree six. Retain the hat at every unmarked edge of the petal
cycle. These actual hats are independent under the explicit geometric domain.

An alleged extra hat edge makes an induced five-cycle through the hub and
two nonadjacent petals. The geometric five-cycle condition supplies a common
degree-five petal. Two retained hats cannot meet such a petal, by the degree
profile. The argument is uniform in the hub degree and the marked positions.
Pair disjointness and evenness are needed later for colouring reconstruction,
not for this geometric independence theorem.
-/

namespace FourColor.GeometricWheelIndependentHats

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SimpleGraph
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
set_option backward.isDefEq.respectTransparency false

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
        fin_cases u <;> fin_cases v
        all_goals simp_all [vertex, cycleGraph_adj', adj_comm]
        all_goals decide +kernel }

variable {V : Type*} [Finite V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (R₀ : SimpleGraphDartRotation.Data G) (geometry : WheelGeometricDomain.Data R₀)
  {n : ℕ} (d : G.Dart)
  (degree : G.degree d.fst = n + 5)
  (pairs : Finset (Index n))

abbrev petal := EvenWheelBoundaryReading.petal R₀ d (n := n)

variable (profile : ∀ i : Index n, G.degree
  (petal R₀ d i) = if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

omit [Finite V] in
include profile in
theorem room (i : Index n) : 5 ≤ G.degree (petal R₀ d i) := by
  rw [profile]
  split <;> omega

abbrev hat := WheelHatReading.hat R₀ d
  (geometry.cyclic) degree
  (geometry.triangular) (room R₀ d pairs profile)

theorem petal_hat_iff (k i : Index n) :
    G.Adj (petal R₀ d k)
      (hat R₀ geometry d degree pairs profile i) ↔ k = i ∨ k = i + 1 :=
  WheelHatReading.petal_hat_iff _ d (geometry.cyclic)
    degree (geometry.triangular) _
    geometry.triangle_facial
    geometry.four_cycle_chord k i

/-- A degree-five petal cannot meet two distinct retained hats. -/
theorem shared_petal_not_five (i j : Index n) (kept_i : i ∉ pairs) (kept_j : j ∉ pairs)
    (different : i ≠ j) (k : Index n)
    (left : G.Adj (petal R₀ d k)
      (hat R₀ geometry d degree pairs profile i))
    (right : G.Adj (petal R₀ d k)
      (hat R₀ geometry d degree pairs profile j)) :
    G.degree (petal R₀ d k) ≠ 5 := by
  intro five
  have pi := (petal_hat_iff R₀ geometry d degree pairs profile k i).mp left
  have pj := (petal_hat_iff R₀ geometry d degree pairs profile k j).mp right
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

/-- The actual outer vertex shared across this petal seam, for
arbitrary petal degrees at least five. -/
abbrev seam := WheelHatReading.hat R₀ d geometry.cyclic degree geometry.triangular
  (fun _ => geometry.minimum_degree _)

theorem petal_seam_iff (k i : Index n) :
    G.Adj (petal R₀ d k) (seam R₀ geometry d degree i) ↔ k = i ∨ k = i + 1 :=
  WheelHatReading.petal_hat_iff _ d geometry.cyclic degree geometry.triangular _
    geometry.triangle_facial geometry.four_cycle_chord k i

omit [Finite V] in
include geometry in
private theorem bridge {h a b x y : V}
    (ha : G.Adj h a) (hb : G.Adj h b) (ax : G.Adj a x) (by_ : G.Adj b y)
    (xy : G.Adj x y) (hx : ¬ G.Adj h x) (hy : ¬ G.Adj h y)
    (ay : ¬ G.Adj a y) (bx : ¬ G.Adj b x) (ab : ¬ G.Adj a b) :
    ∃ f, G.degree f = 5 ∧ G.Adj h f ∧ G.Adj f x ∧ G.Adj f y := by
  let cycle := induced_five G h a x y b
    ⟨ha.ne, (fun e => bx (e ▸ hb.symm)), (fun e => ay (e ▸ ha.symm)), hb.ne, ax.ne,
      (fun e => hy (e ▸ ha)), (fun e => bx (e ▸ ax)), xy.ne,
      (fun e => hx (e.symm ▸ hb)), by_.ne.symm⟩
    ⟨ha,ax,xy,by_.symm,hb.symm⟩ ⟨hx,hy,ay,ab,fun e => bx e.symm⟩
  obtain ⟨f,hf,all⟩ := geometry.five_filling cycle
  exact ⟨f,hf,(all 0).symm,all 2,all 3⟩

omit [Finite V] in
include geometry in
/-- Each edge between vertices at distance two from the hub is
supported on a single neighbour of the hub. -/
theorem shared_neighbour {h a b x y : V}
    (ha : G.Adj h a) (hb : G.Adj h b) (ax : G.Adj a x) (by_ : G.Adj b y)
    (xy : G.Adj x y) (hx : ¬ G.Adj h x) (hy : ¬ G.Adj h y) :
    ∃ f, G.Adj h f ∧ G.Adj f x ∧ G.Adj f y := by
  by_cases ay : G.Adj a y
  · exact ⟨_,ha,ax,ay⟩
  by_cases bx : G.Adj b x
  · exact ⟨_,hb,bx,by_⟩
  have ab : ¬ G.Adj a b := by
    intro e
    rcases geometry.four_cycle_chord a x y b ax xy by_.symm e.symm
        (fun eq => hy (eq ▸ ha)) (fun eq => hx (eq.symm ▸ hb)) with t|t
    · exact ay t
    exact bx t.symm
  obtain ⟨f,_,out⟩ := bridge R₀ geometry ha hb ax by_ xy hx hy ay bx ab
  exact ⟨f,out⟩

/-- An edge between two hats forces them to flank the very same
degree-five petal. No assumptions on the other degrees are needed. -/
theorem adjacent_seams (i j : Index n)
    (edge : G.Adj (seam R₀ geometry d degree i) (seam R₀ geometry d degree j)) :
    ∃ k : Index n, G.degree (petal R₀ d k) = 5 ∧
      G.Adj (petal R₀ d k) (seam R₀ geometry d degree i) ∧
      G.Adj (petal R₀ d k) (seam R₀ geometry d degree j) := by
  let R := R₀
  let cyc := geometry.cyclic
  let tri := geometry.triangular
  have facial := fun a b c => geometry.triangle_facial
    (a := a) (b := b) (c := c)
  have chord := fun a b c e => geometry.four_cycle_chord
    (a := a) (b := b) (c := c) (e := e)
  have distinct : i ≠ j := fun eq => by
    rw [eq] at edge
    exact G.irrefl edge
  obtain ⟨a, b, member_a, member_b, ab, apart⟩ := nonadjacent_ends i j distinct
  have a_out := endpoint_exclusion ab apart member_b
  have b_out := endpoint_exclusion ab.symm (fun h => apart (Or.symm h)) member_a
  let pa := petal R₀ d a
  let pb := petal R₀ d b
  let x := seam R₀ geometry d degree i
  let y := seam R₀ geometry d degree j
  have xy : G.Adj x y := edge
  have hpa : G.Adj d.fst pa :=
    EvenWheelBoundaryReading.petal_adjacent R d a
  have hpb : G.Adj d.fst pb :=
    EvenWheelBoundaryReading.petal_adjacent R d b
  have pax : G.Adj pa x :=
    (petal_seam_iff R₀ geometry d degree a i).mpr member_a
  have pby : G.Adj pb y :=
    (petal_seam_iff R₀ geometry d degree b j).mpr member_b
  have nhx : ¬ G.Adj d.fst x :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri _ facial i
  have nhy : ¬ G.Adj d.fst y :=
    WheelHatReading.hub_not_adj_hat R d cyc degree tri _ facial j
  have napy : ¬ G.Adj pa y := fun h => a_out
    ((petal_seam_iff R₀ geometry d degree a j).mp h)
  have nbpx : ¬ G.Adj pb x := fun h => b_out
    ((petal_seam_iff R₀ geometry d degree b i).mp h)
  have napb : ¬ G.Adj pa pb := fun h => apart
    ((EvenWheelBoundaryReading.petal_edge_iff R d cyc degree tri facial a b).mp h)
  obtain ⟨f,five,to_hub,fx,fy⟩ := bridge R₀ geometry hpa hpb pax pby xy nhx nhy napy nbpx napb
  obtain ⟨k, hk⟩ := WheelNeighborhood.covers R d cyc degree to_hub
  exact ⟨k,by rw [← hk] at five; exact five,
    by rw [← hk] at fx; exact fx,by rw [← hk] at fy; exact fy⟩

/-- The degree profile and native five-cycle theorem exclude all extra
edges among retained hats, at every hub degree at least five. -/
theorem independent (i j : Index n) (kept_i : i ∉ pairs) (kept_j : j ∉ pairs) :
    ¬ G.Adj (hat R₀ geometry d degree pairs profile i)
      (hat R₀ geometry d degree pairs profile j) := by
  intro edge
  obtain ⟨k,h,l,r⟩ := adjacent_seams R₀ geometry d degree i j edge
  have ne : i ≠ j := by
    rintro rfl
    exact G.irrefl edge
  exact shared_petal_not_five R₀ geometry d degree pairs profile i j kept_i kept_j ne k l r h

/-- The retained set contains the actual shared hat vertices, with their
native identities preserved. -/
def retained : Set (V) :=
  {v | ∃ i : Index n, i ∉ pairs ∧ hat R₀ geometry d degree pairs profile i = v}

/-- This is the independence guard required by joint reconstruction,
expressed on actual vertices rather than merely on their indices. -/
theorem retained_independent : ∀ u ∈ retained R₀ geometry d degree pairs profile,
    ∀ v ∈ retained R₀ geometry d degree pairs profile,
      ¬ G.Adj u v := by
  rintro u ⟨i, hi, rfl⟩ v ⟨j, hj, rfl⟩
  exact independent R₀ geometry d degree pairs profile i j hi hj

end
end FourColor.GeometricWheelIndependentHats
