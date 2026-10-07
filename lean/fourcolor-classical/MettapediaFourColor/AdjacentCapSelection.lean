import MettapediaFourColor.AdjacentCapSourceRepair
import MettapediaFourColor.KempeCupLift
import MettapediaFourColor.KempeComponentSwitch

/-!
# Selecting the adjacent-cap route on the original exterior

After the displayed caps close, four active ports remain. Opposite-parity
matching forces the seed to the side or corner exit. Reverse lifting
determines the hidden cap choices in the side branch; the guarded corner
law reads its pair directly back to the original matching.
-/

namespace FourColor.AdjacentCapSelection

open Color KempeCupSplice KempeCupLift AdjacentCapSourceRepair
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

theorem middle_exit (mate : Fin 6 → Fin 6) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (hplanar : IsNoncrossingMatching mate) :
    close mate 0 1 4 = 3 ∨ close mate 0 1 4 = 5 := by
  have inv := involutive mate hinv 0 1
  have cap := cap_left mate hinv hfree (0 : Fin 6) 1 (by decide)
  have excluded := pair_excludes _ inv 0 1 cap (4 : Fin 6) (by decide) (by decide)
  have parity := close_parity mate (endpoint_parity 3 mate hinv hfree hplanar)
    (0 : Fin 6) 1 rfl 4
  have notone : (close mate 0 1 4).val ≠ 1 := fun h => excluded.2 (Fin.ext h)
  have bound := (close mate 0 1 4).isLt
  have values : (close mate 0 1 4).val = 3 ∨ (close mate 0 1 4).val = 5 := by omega
  exact values.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

theorem outer_exit (mate : Fin 8 → Fin 8) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (hplanar : IsNoncrossingMatching mate) :
    close (close mate 0 1) 2 3 6 = 5 ∨ close (close mate 0 1) 2 3 6 = 7 := by
  have inv₁ := involutive mate hinv 0 1
  have free₁ := fixedPointFree mate hfree 0 1
  have inv₂ := involutive (close mate 0 1) inv₁ 2 3
  have cap₁ := cap_left mate hinv hfree (0 : Fin 8) 1 (by decide)
  have retained := close_retains (close mate 0 1) inv₁ 2 3 0 1 cap₁
    (by decide) (by decide) (by decide) (by decide)
  have cap₂ := cap_left (close mate 0 1) inv₁ free₁ (2 : Fin 8) 3 (by decide)
  have excluded₁ := pair_excludes _ inv₂ 0 1 retained (6 : Fin 8) (by decide) (by decide)
  have excluded₂ := pair_excludes _ inv₂ 2 3 cap₂ (6 : Fin 8) (by decide) (by decide)
  have parity := close_parity _
    (close_parity mate (endpoint_parity 4 mate hinv hfree hplanar) (0 : Fin 8) 1 rfl)
    (2 : Fin 8) 3 rfl 6
  have notone : (close (close mate 0 1) 2 3 6).val ≠ 1 :=
    fun h => excluded₁.2 (Fin.ext h)
  have notthree : (close (close mate 0 1) 2 3 6).val ≠ 3 :=
    fun h => excluded₂.2 (Fin.ext h)
  have bound := (close (close mate 0 1) 2 3 6).isLt
  have values : (close (close mate 0 1) 2 3 6).val = 5 ∨
      (close (close mate 0 1) 2 3 6).val = 7 := by omega
  exact values.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))

/-- The middle side branch determines its one hidden cap choice. -/
theorem middle_side_choice (mate : Fin 6 → Fin 6) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (branch : close mate 0 1 4 = 5) :
    ∃ hiddenRight : Bool,
      Coherent mate (fun i => sideMask false hiddenRight (middlePorts i)) := by
  let observation := pairChoice (close mate 0 1) 4
  let hiddenRight := observation (mate 0)
  have selected := coherent_liftMany mate hinv hfree [(0,1)] (by decide +kernel) observation
    (pairChoice_coherent _ (involutive mate hinv 0 1) 4)
  have same : lift mate 0 1 observation =
      (fun i => sideMask false hiddenRight (middlePorts i)) := by
    funext i
    fin_cases i <;>
      simp [lift, observation, hiddenRight, pairChoice, branch, middlePorts, sideMask]
  exact ⟨hiddenRight, same ▸ selected⟩

/-- Both outer side branches retain the correlated choices of the two caps. -/
theorem outer_side_choice (mate : Fin 8 → Fin 8) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (branch : close (close mate 0 1) 2 3 6 = 7) :
    ∃ hiddenLeft hiddenRight : Bool,
      Coherent mate (fun i => sideMask hiddenLeft hiddenRight (outerPorts i)) := by
  let observation := pairChoice (close (close mate 0 1) 2 3) 6
  let leftChoice := lift (close mate 0 1) 2 3 observation
  let hiddenLeft := observation (close mate 0 1 2)
  let hiddenRight := leftChoice (mate 0)
  have selected := coherent_liftMany mate hinv hfree [(0,1),(2,3)]
    (by decide +kernel) observation
    (pairChoice_coherent _ (involutive _ (involutive mate hinv 0 1) 2 3) 6)
  have same : lift mate 0 1 leftChoice =
      (fun i => sideMask hiddenLeft hiddenRight (outerPorts i)) := by
    funext i
    fin_cases i <;>
      simp [lift, leftChoice, observation, hiddenLeft, hiddenRight,
        pairChoice, branch, outerPorts, sideMask]
  exact ⟨hiddenLeft, hiddenRight, same ▸ selected⟩

/-- A faithful linear reading preserves and reflects cyclic chord crossing. -/
theorem crossing_embed {m n : ℕ} (embed : Fin m → Fin n) (ordered : StrictMono embed)
    (a b x y : Fin m) :
    ChordsCross (embed a) (embed b) (embed x) (embed y) ↔ ChordsCross a b x y := by
  have ordered_cross (a b x y : Fin m) (ab : a ≤ b) (xy : x ≤ y) :
      ChordsCross (embed a) (embed b) (embed x) (embed y) ↔ ChordsCross a b x y := by
    have eab : (embed a).val ≤ (embed b).val := ordered.monotone ab
    have exy : (embed x).val ≤ (embed y).val := ordered.monotone xy
    have ab' : a.val ≤ b.val := ab
    have xy' : x.val ≤ y.val := xy
    have lt (u v : Fin m) : (embed u).val < (embed v).val ↔ u.val < v.val :=
      ordered.lt_iff_lt
    simp only [ChordsCross, min_eq_left eab, max_eq_right eab,
      min_eq_left exy, max_eq_right exy, min_eq_left ab', max_eq_right ab',
      min_eq_left xy', max_eq_right xy', lt]
  rcases le_total a b with ab | ba <;> rcases le_total x y with xy | yx
  · exact ordered_cross a b x y ab xy
  · simpa only [crossing_right_swap] using ordered_cross a b y x ab yx
  · simpa only [crossing_left_swap] using ordered_cross b a x y ba xy
  · simpa only [crossing_left_swap, crossing_right_swap] using ordered_cross b a y x ba yx

def middleRank : Fin 11 → Fin 6 := ![0,0,1,0,2,0,3,0,4,5,0]
def outerRank : Fin 11 → Fin 8 := ![0,0,1,0,2,3,4,5,6,7,0]

theorem middle_inverse : ∀ i, middleRank (middlePorts i) = i := by decide +kernel
theorem middle_cover : ∀ i, word 1 i ≠ c1 → middlePorts (middleRank i) = i := by
  decide +kernel
theorem middle_active : ∀ i, word 1 (middlePorts i) ≠ c1 := by decide +kernel
theorem middle_ordered : StrictMono middlePorts := by decide +kernel

theorem outer_inverse : ∀ i, outerRank (outerPorts i) = i := by decide +kernel
theorem outer_cover : ∀ l, l ≠ 1 →
    ∀ i, word l i ≠ c1 → outerPorts (outerRank i) = i := by decide +kernel
theorem outer_active : ∀ l, l ≠ 1 → ∀ i, word l (outerPorts i) ≠ c1 := by decide +kernel
theorem outer_ordered : StrictMono outerPorts := by decide +kernel

/-- The supplied exterior determines the complete middle active matching. -/
theorem middle_matching (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word 1)) w) :
    ∃ mate : Fin 6 → Fin 6, Function.Involutive mate ∧
      (∀ i, mate i ≠ i) ∧ IsNoncrossingMatching mate ∧
      ∀ i, middlePorts (mate i) = exteriorPartner 1 w accepted (middlePorts i) := by
  have spec := exteriorPartner_spec 1 w accepted
  let mate := fun i => middleRank (exteriorPartner 1 w accepted (middlePorts i))
  obtain ⟨reading, inv, free⟩ := KempeMajorityRepair.active_mate (word 1)
    (exteriorPartner 1 w accepted) spec.1 spec.2.2.1 middlePorts middleRank
    middle_inverse middle_cover middle_active
  refine ⟨mate, inv, free, ?_, reading⟩
  intro a b crossing
  have large := (crossing_embed middlePorts middle_ordered a (mate a) b (mate b)).mpr crossing
  rw [reading a, reading b] at large
  exact spec.2.1 (middlePorts a) (middlePorts b) large

/-- Both outer source forms retain every active component of their exterior. -/
theorem outer_matching (l : Fin 3) (outer : l ≠ 1) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) :
    ∃ mate : Fin 8 → Fin 8, Function.Involutive mate ∧
      (∀ i, mate i ≠ i) ∧ IsNoncrossingMatching mate ∧
      ∀ i, outerPorts (mate i) = exteriorPartner l w accepted (outerPorts i) := by
  have spec := exteriorPartner_spec l w accepted
  let mate := fun i => outerRank (exteriorPartner l w accepted (outerPorts i))
  obtain ⟨reading, inv, free⟩ := KempeMajorityRepair.active_mate (word l)
    (exteriorPartner l w accepted) spec.1 spec.2.2.1 outerPorts outerRank
    outer_inverse (outer_cover l outer) (outer_active l outer)
  refine ⟨mate, inv, free, ?_, reading⟩
  intro a b crossing
  have large := (crossing_embed outerPorts outer_ordered a (mate a) b (mate b)).mpr crossing
  rw [reading a, reading b] at large
  exact spec.2.1 (outerPorts a) (outerPorts b) large

/-- Joint choices transport through a complete reading of active ports. -/
theorem coherent_transport {m n : ℕ} (c : Fin n → Color)
    (large : Fin n → Fin n) (fixed : ∀ i, large i = i ↔ c i = c1)
    (embed : Fin m → Fin n) (rank : Fin n → Fin m)
    (cover : ∀ i, c i ≠ c1 → embed (rank i) = i)
    (small : Fin m → Fin m) (reading : ∀ i, embed (small i) = large (embed i))
    (largeChoice : Fin n → Bool) (smallChoice : Fin m → Bool)
    (observed : ∀ i, largeChoice (embed i) = smallChoice i)
    (coherent : Coherent small smallChoice) : Coherent large largeChoice := by
  intro i
  by_cases inactive : c i = c1
  · rw [(fixed i).mpr inactive]
  have hi := cover i inactive
  calc
    largeChoice (large i) = largeChoice (embed (small (rank i))) := by
      rw [reading, hi]
    _ = smallChoice (small (rank i)) := observed _
    _ = smallChoice (rank i) := coherent _
    _ = largeChoice (embed (rank i)) := (observed _).symm
    _ = largeChoice i := congrArg largeChoice hi

theorem side_mask_active : ∀ l hiddenLeft hiddenRight,
    LegalSide l hiddenLeft → ∀ i, sideMask hiddenLeft hiddenRight i = true →
      word l i ≠ c1 := by decide +kernel

/-- The side selector switches only whole original exterior components. -/
theorem side_matched_repair {m : ℕ} (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w)
    (embed : Fin m → Fin 11) (rank : Fin 11 → Fin m)
    (cover : ∀ i, word l i ≠ c1 → embed (rank i) = i)
    (mate : Fin m → Fin m)
    (reading : ∀ i, embed (mate i) = exteriorPartner l w accepted (embed i))
    (hiddenLeft hiddenRight : Bool) (legal : LegalSide l hiddenLeft)
    (coherent : Coherent mate (fun i => sideMask hiddenLeft hiddenRight (embed i))) :
    matchg [] (trace (List.ofFn (sideBoundary l hiddenLeft hiddenRight))) w ∧
      ∃ colour : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, colour (StripResponseSummary.port i) = sideBoundary l hiddenLeft hiddenRight i := by
  have spec := exteriorPartner_spec l w accepted
  have largeChoice := coherent_transport (word l) (exteriorPartner l w accepted)
    spec.2.2.1 embed rank cover mate reading
    (sideMask hiddenLeft hiddenRight) (fun i => sideMask hiddenLeft hiddenRight (embed i))
    (by intro i; rfl) coherent
  have changed := KempeComponentSwitch.mask_switch (word l) w accepted
    (exteriorPartner l w accepted) spec.1 spec.2.2.1 spec.2.2.2
    (sideMask hiddenLeft hiddenRight) largeChoice (side_mask_active l _ _ legal)
  change matchg [] (List.ofFn (AdjacentCapSourceRepair.flip
    (word l) (sideMask hiddenLeft hiddenRight))) w at changed
  rw [← side_trace l hiddenLeft hiddenRight legal] at changed
  exact ⟨changed, sideColouring l hiddenLeft hiddenRight legal,
    side_outer l hiddenLeft hiddenRight legal⟩

theorem middle_repair (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word 1)) w) :
    ∃ b : StripResponseSummary.Boundary, matchg [] (trace (List.ofFn b)) w ∧
      ∃ colour : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, colour (StripResponseSummary.port i) = b i := by
  obtain ⟨mate, inv, free, planar, reading⟩ := middle_matching w accepted
  rcases middle_exit mate inv free planar with corner | side
  · exact ⟨cornerBoundary 1, middle_corner_repair w accepted mate inv free planar reading corner⟩
  · obtain ⟨hiddenRight, coherent⟩ := middle_side_choice mate inv free side
    exact ⟨sideBoundary 1 false hiddenRight,
      side_matched_repair 1 w accepted middlePorts middleRank middle_cover mate reading
        false hiddenRight (by intro _; rfl) coherent⟩

theorem outer_repair (l : Fin 3) (outer : l ≠ 1) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) :
    ∃ b : StripResponseSummary.Boundary, matchg [] (trace (List.ofFn b)) w ∧
      ∃ colour : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, colour (StripResponseSummary.port i) = b i := by
  obtain ⟨mate, inv, free, planar, reading⟩ := outer_matching l outer w accepted
  rcases outer_exit mate inv free planar with corner | side
  · exact ⟨cornerBoundary l,
      outer_corner_repair l outer w accepted mate inv free planar reading corner⟩
  · obtain ⟨hiddenLeft, hiddenRight, coherent⟩ := outer_side_choice mate inv free side
    have legal : LegalSide l hiddenLeft := fun h => False.elim (outer h)
    exact ⟨sideBoundary l hiddenLeft hiddenRight,
      side_matched_repair l w accepted outerPorts outerRank (outer_cover l outer) mate reading
        hiddenLeft hiddenRight legal coherent⟩

/-- Every accepted exterior of the three base forms has a compatible full
source reconstruction, selected structurally from its original matching. -/
theorem base_repair (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) :
    ∃ b : StripResponseSummary.Boundary, matchg [] (trace (List.ofFn b)) w ∧
      ∃ colour : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, colour (StripResponseSummary.port i) = b i := by
  by_cases middle : l = 1
  · subst l
    exact middle_repair w accepted
  · exact outer_repair l middle w accepted

/-- The chosen trace belongs to the complete source colouring relation. -/
theorem base_graph_repair (l : Fin 3) (w : Chromogram)
    (accepted : matchg [] (List.ofFn (word l)) w) :
    ∃ et, matchg [] et w ∧ KempeBoundarySplit.GraphTrace
      TriangleStripAnchors.input0099.graph TriangleStripAnchors.input0099.boundary et := by
  obtain ⟨b, matched, colour, boundary⟩ := base_repair l w accepted
  have read : TriangleStripAnchors.input0099.boundary.map colour = List.ofFn b := by
    change (List.finRange 11).map (fun i => colour (StripResponseSummary.port i)) = _
    simp only [boundary, ← List.ofFn_eq_map]
  exact ⟨trace (List.ofFn b), matched, colour, by rw [read]⟩

/-- Every Kempe-closed exterior containing a base input admits a compatible
complete source colouring. All joint choices belong to that same exterior. -/
theorem base_coclosure (l : Fin 3) :
    KempeCoclosure (KempeBoundarySplit.GraphTrace TriangleStripAnchors.input0099.graph
      TriangleStripAnchors.input0099.boundary) (List.ofFn (word l)) := by
  intro outside closed initial
  obtain ⟨_, w, accepted, all⟩ := closed _ initial
  obtain ⟨et, matched, colouring⟩ := base_graph_repair l w accepted
  exact ⟨et, colouring, all et matched⟩

end FourColor.AdjacentCapSelection
