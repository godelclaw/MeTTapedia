import MettapediaFourColor.WheelHatReading

/-!
# One actual free neighbour per matched wheel petal

Disjoint marks designate adjacent pentagon pairs. All other petals are
hexagonal. Reading the complete cyclic stars supplies the free neighbours
and all attachments to the retained hats. A paired pair of petals uses the
same actual free vertex across its shared facial seam.
-/

namespace FourColor.EvenWheelAttachmentReading

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index Port)
open Fin.NatCast Fin.CommRing

noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (degree : G.degree d.fst = n + 5)
  (tri : Triangular rotation) (pairs : Finset (Index n))

abbrev petal := EvenWheelBoundaryReading.petal rotation d (n := n)

variable (profile : ∀ i : Index n, G.degree (petal rotation d i) =
  if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

omit [Finite V] in
include profile in
theorem room (i : Index n) : 5 ≤ G.degree (petal rotation d i) := by
  rw [profile]
  split <;> omega

def point (i : Index n) (p : ℕ) : V :=
  (WheelNeighborhood.around rotation
    (EvenWheelBoundaryReading.base rotation d cyclic degree tri i) p).snd

theorem point_adj (i : Index n) (p : ℕ) : G.Adj (petal rotation d i)
    (point rotation d cyclic degree tri i p) := by
  have edge := (WheelNeighborhood.around rotation
    (EvenWheelBoundaryReading.base rotation d cyclic degree tri i) p).adj
  rw [WheelNeighborhood.around_fst] at edge
  exact edge

theorem point_injective (i : Index n) {p q : ℕ}
    (hp : p < G.degree (petal rotation d i))
    (hq : q < G.degree (petal rotation d i))
    (eq : point rotation d cyclic degree tri i p = point rotation d cyclic degree tri i q) :
    p = q := by
  have same := WheelNeighborhood.neighbor_injective rotation
    (EvenWheelBoundaryReading.base rotation d cyclic degree tri i) cyclic rfl
    (show 0 < G.degree (petal rotation d i) by omega)
    (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) eq
  exact congrArg Fin.val same

abbrev hat := WheelHatReading.hat rotation d cyclic degree tri
  (room rotation d pairs profile)

theorem before (i : Index n) : hat rotation d cyclic degree tri pairs profile (i - 1) =
    point rotation d cyclic degree tri i 3 := by
  simp only [hat, WheelHatReading.hat, WheelHatReading.port,
    EvenWheelBoundaryReading.boundary, sub_add_cancel, point, WheelNeighborhood.neighbor]

theorem after (i : Index n) : point rotation d cyclic degree tri i
    (G.degree (petal rotation d i) - 1) = hat rotation d cyclic degree tri pairs profile i :=
  EvenWheelBoundaryReading.last_seam rotation d cyclic degree tri i

def free (i : Index n) : V :=
  point rotation d cyclic degree tri i (if i - 1 ∈ pairs then 3 else 4)

theorem free_adj (i : Index n) : G.Adj (petal rotation d i)
    (free rotation d cyclic degree tri pairs i) :=
  point_adj rotation d cyclic degree tri i _

include profile in
/-- The two petals of a marked pentagon pair share one vertex, rather
than making independent choices of free colours. -/
theorem paired_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) (marked : i ∈ pairs) :
    free rotation d cyclic degree tri pairs i =
      free rotation d cyclic degree tri pairs (i + 1) := by
  have previous : i - 1 ∉ pairs := by
    intro h
    exact disjoint (i - 1) h (by simpa only [sub_add_cancel] using marked)
  have five : G.degree (petal rotation d i) = 5 := by
    rw [profile, ite_eq_left (Or.inl marked)]
  simp only [free, ite_eq_right previous, add_sub_cancel_right, ite_eq_left marked]
  have seam := EvenWheelBoundaryReading.last_seam rotation d cyclic degree tri i
  simpa only [five, point] using seam

def retained : Set V := {v | ∃ i : Index n, i ∉ pairs ∧
  hat rotation d cyclic degree tri pairs profile i = v}

include profile in
/-- Each designated free neighbour is an actual position on the complete
joint boundary, including the shared position of a pentagon pair. -/
theorem free_on_boundary (i : Index n) :
    ∃ p : Port rotation d (n := n),
      EvenWheelBoundaryReading.boundary rotation d cyclic degree tri p =
        free rotation d cyclic degree tri pairs i := by
  by_cases previous : i - 1 ∈ pairs
  · refine ⟨WheelHatReading.port rotation d (room rotation d pairs profile) (i - 1), ?_⟩
    change hat rotation d cyclic degree tri pairs profile (i - 1) = _
    simpa only [free, ite_eq_left previous] using
      before rotation d cyclic degree tri pairs profile i
  by_cases current : i ∈ pairs
  · have five : G.degree (petal rotation d i) = 5 := by
      rw [profile, ite_eq_left (Or.inl current)]
    refine ⟨WheelHatReading.port rotation d (room rotation d pairs profile) i, ?_⟩
    change hat rotation d cyclic degree tri pairs profile i = _
    simpa only [free, ite_eq_right previous, five] using
      (after rotation d cyclic degree tri pairs profile i).symm
  · have six : G.degree (petal rotation d i) = 6 := by
      rw [profile, ite_eq_right (not_or.mpr ⟨current, previous⟩)]
    refine ⟨⟨i, ⟨⟨4, by change 4 < G.degree (petal rotation d i); omega⟩,
      (show 3 ≤ 4 by omega), (show 4 + 1 < G.degree (petal rotation d i) by omega)⟩⟩, ?_⟩
    simp only [EvenWheelBoundaryReading.boundary, WheelNeighborhood.neighbor,
      free, ite_eq_right previous, point]

variable (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
  Corner rotation a b c ∨ Corner rotation a c b)
  (chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
    a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e)

include profile in
theorem free_ne_hub (i : Index n) : free rotation d cyclic degree tri pairs i ≠ d.fst := by
  obtain ⟨p, eq⟩ := free_on_boundary rotation d cyclic degree tri pairs profile i
  exact eq ▸ EvenWheelBoundaryReading.boundary_ne_hub rotation d cyclic degree tri p

include profile facial in
theorem free_ne_petal (i j : Index n) : free rotation d cyclic degree tri pairs i ≠
    petal rotation d j := by
  obtain ⟨p, eq⟩ := free_on_boundary rotation d cyclic degree tri pairs profile i
  exact eq ▸ EvenWheelBoundaryReading.boundary_ne_petal rotation d cyclic degree tri facial p j

include facial chord in
/-- The free neighbour cannot be one of the retained hats. The proof uses
actual star positions and retained identities, not an available-colour set. -/
theorem free_not_retained (i : Index n) : free rotation d cyclic degree tri pairs i ∉
    retained rotation d cyclic degree tri pairs profile := by
  rintro ⟨j, kept, eq⟩
  have edge : G.Adj (petal rotation d i) (hat rotation d cyclic degree tri pairs profile j) := by
    rw [eq]
    exact free_adj rotation d cyclic degree tri pairs i
  rcases (WheelHatReading.petal_hat_iff rotation d cyclic degree tri _ facial chord i j).mp
      edge with current | previous
  · subst j
    by_cases before_marked : i - 1 ∈ pairs
    · have same : point rotation d cyclic degree tri i 3 =
          point rotation d cyclic degree tri i (G.degree (petal rotation d i) - 1) := by
        rw [after rotation d cyclic degree tri pairs profile i, eq]
        simp only [free, ite_eq_left before_marked]
      have equal := point_injective rotation d cyclic degree tri i
        (show 3 < G.degree (petal rotation d i) by
          have := room rotation d pairs profile i; omega)
        (show G.degree (petal rotation d i) - 1 < G.degree (petal rotation d i) by
          have := room rotation d pairs profile i; omega) same
      have := room rotation d pairs profile i
      omega
    · have six : G.degree (petal rotation d i) = 6 := by
        rw [profile, ite_eq_right (not_or.mpr ⟨kept, before_marked⟩)]
      have same : point rotation d cyclic degree tri i 4 =
          point rotation d cyclic degree tri i 5 := by
        simpa only [six, free, ite_eq_right before_marked] using
          (eq.symm.trans (after rotation d cyclic degree tri pairs profile i).symm)
      have equal := point_injective rotation d cyclic degree tri i
        (show 4 < G.degree (petal rotation d i) by omega)
        (show 5 < G.degree (petal rotation d i) by omega) same
      omega
  · have index : j = i - 1 := by rw [previous]; simp only [add_sub_cancel_right]
    subst j
    have same : point rotation d cyclic degree tri i 4 =
        point rotation d cyclic degree tri i 3 := by
      simpa only [free, ite_eq_right kept] using
        (eq.symm.trans (before rotation d cyclic degree tri pairs profile i))
    have equal := point_injective rotation d cyclic degree tri i
      (show 4 < G.degree (petal rotation d i) by
        have := room rotation d pairs profile i; omega)
      (show 3 < G.degree (petal rotation d i) by
        have := room rotation d pairs profile i; omega) same
    omega

include profile in
/-- Disjoint pentagon pairing supplies the complete attachment guard:
every exterior neighbour is either retained or is the same designated
free vertex used in reconstruction. -/
theorem attachments (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) {v : V} (adj : G.Adj (petal rotation d i) v)
    (not_hub : v ≠ d.fst) (not_petal : ∀ j : Index n, v ≠ petal rotation d j) :
    v ∈ retained rotation d cyclic degree tri pairs profile ∨
      v = free rotation d cyclic degree tri pairs i := by
  obtain ⟨k, bound, eq⟩ := FacialStarCompletion.covers rotation cyclic
    (EvenWheelBoundaryReading.base rotation d cyclic degree tri i)
    (⟨(petal rotation d i, v), adj⟩ : G.Dart) rfl
  have value : point rotation d cyclic degree tri i k = v :=
    congrArg (fun e : G.Dart => e.snd) eq
  change k < G.degree (petal rotation d i) at bound
  have lower : 3 ≤ k := by
    by_contra hn
    interval_cases k
    · exact not_petal (i + 1) value.symm
    · exact not_hub (value.symm.trans
        (EvenWheelBoundaryReading.around_one rotation d cyclic degree tri i))
    · exact not_petal (i - 1) (value.symm.trans
        (EvenWheelBoundaryReading.around_two rotation d cyclic degree tri i))
  have upper : G.degree (petal rotation d i) ≤ 6 := by
    rw [profile]; split <;> omega
  have upper_k : k ≤ 5 := by omega
  interval_cases k
  · by_cases previous : i - 1 ∈ pairs
    · right
      simpa only [free, ite_eq_left previous] using value.symm
    · left
      exact ⟨i - 1, previous,
        (before rotation d cyclic degree tri pairs profile i).trans value⟩
  · by_cases previous : i - 1 ∈ pairs
    · have current : i ∉ pairs := by
        simpa only [sub_add_cancel] using disjoint (i - 1) previous
      have five : G.degree (petal rotation d i) = 5 := by
        rw [profile, ite_eq_left (Or.inr previous)]
      left
      refine ⟨i, current, ?_⟩
      have last := after rotation d cyclic degree tri pairs profile i
      rw [five] at last
      exact last.symm.trans value
    · right
      simpa only [free, ite_eq_right previous] using value.symm
  · have six : G.degree (petal rotation d i) = 6 := by omega
    have current : i ∉ pairs := by
      intro marked
      have five : G.degree (petal rotation d i) = 5 := by
        rw [profile, ite_eq_left (Or.inl marked)]
      omega
    left
    refine ⟨i, current, ?_⟩
    have last := after rotation d cyclic degree tri pairs profile i
    rw [six] at last
    exact last.symm.trans value

end
end FourColor.EvenWheelAttachmentReading
