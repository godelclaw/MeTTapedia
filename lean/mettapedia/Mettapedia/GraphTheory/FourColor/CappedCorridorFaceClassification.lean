import Mettapedia.GraphTheory.FourColor.ZigzagTubeFaceClassification
import Mettapedia.GraphTheory.FourColor.CappedCorridorSeamFaces

/-!
# All facial lengths derived from the corridor constructor

The two cap interiors have their literal cycle length. Each cap interface
closes a three-step corridor arc with two cap steps, giving five distinct
darts. The remaining faces are the internal seam hexagons. The classification
holds at every height and attachment phase, including the smaller maps.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open OpenTangleMarkedFace ZigzagRing ExactFacialCycle Fin.NatCast

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
section Literal
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

private abbrev capCoordinate (d : CapDart k) : (literalClosed k hk T).D :=
  composeDartEquiv (.inl d)

private theorem phi_cap_port (b : Fin k ⊕ Fin k) :
    (literalClosed k hk T).phi (composeDartEquiv (.inl (.inr b))) =
      composeDartEquiv (.inr (openPhi (asOpen T) (.inr b))) := rfl

private theorem phi_tube_interior (d : I) :
    (literalClosed k hk T).phi (composeDartEquiv (.inr (.inl d))) =
      composeDartEquiv (.inr (openPhi (asOpen T) (.inl d))) := rfl

def interfaceCapEdge : Fin k ⊕ Fin k → CapInterior k
  | .inl i => .inl (i + 1, false)
  | .inr i => .inr (i, true)

private theorem phi_tube_next_port (b : Fin k ⊕ Fin k) :
    (literalClosed k hk T).phi
      (composeDartEquiv (.inr (.inr (boundaryNext k b)))) =
        composeDartEquiv (.inl (.inl (interfaceCapEdge k b))) := by
  rcases b with i | i
  · rfl
  · change capCoordinate k hk T (.inl (.inr ((i - 1) + 1, true))) =
      capCoordinate k hk T (.inl (.inr (i, true)))
    simp

private theorem phi_interface_cap_edge (b : Fin k ⊕ Fin k) :
    (literalClosed k hk T).phi
      (composeDartEquiv (.inl (.inl (interfaceCapEdge k b)))) =
        composeDartEquiv (.inl (.inr b)) := by
  rcases b with i | i
  · change capCoordinate k hk T (.inr (.inl ((i + 1) - 1))) =
      capCoordinate k hk T (.inr (.inl i))
    simp
  · rfl

def interfaceCycle (b : Fin k ⊕ Fin k) (a c : I) : Fin 5 → (literalClosed k hk T).D :=
  fun p => composeDartEquiv
    (![.inl (.inr b), .inr (.inl a), .inr (.inl c),
      .inr (.inr (boundaryNext k b)), .inl (.inl (interfaceCapEdge k b))] p)

theorem interfaceCycle_distinct (b : Fin k ⊕ Fin k) (a c : I) (ne : a ≠ c) :
    Function.Injective (interfaceCycle k hk T b a c) := by
  intro x y eq
  have eq' := composeDartEquiv.injective eq
  fin_cases x <;> fin_cases y <;> simp_all [interfaceCycle]

theorem interfaceCycle_step (b : Fin k ⊕ Fin k) (a c : I)
    (ha : openPhi (asOpen T) (.inr b) = .inl a)
    (hc : openPhi (asOpen T) (.inl a) = .inl c)
    (hr : openPhi (asOpen T) (.inl c) = .inr (boundaryNext k b)) :
    ∀ p, (literalClosed k hk T).phi (interfaceCycle k hk T b a c p) =
      interfaceCycle k hk T b a c (p + 1) := by
  intro p
  fin_cases p
  · change (literalClosed k hk T).phi (composeDartEquiv (.inl (.inr b))) = _
    rw [phi_cap_port, ha]
    rfl
  · change (literalClosed k hk T).phi (composeDartEquiv (.inr (.inl a))) = _
    rw [phi_tube_interior, hc]
    rfl
  · change (literalClosed k hk T).phi (composeDartEquiv (.inr (.inl c))) = _
    rw [phi_tube_interior, hr]
    rfl
  · exact phi_tube_next_port k hk T b
  · exact phi_interface_cap_edge k hk T b

/-- Both sides of every cap interface have exactly five facial darts. -/
theorem interface_face_five (h : BoundaryThree k T) (b : Fin k ⊕ Fin k) :
    ∃ a c : I,
      openPhi (asOpen T) (.inr b) = .inl a ∧
      openPhi (asOpen T) (.inl a) = .inl c ∧
      (∀ p : Fin 5,
        ((literalClosed k hk T).faceOrbit (interfaceCycle k hk T b a c p)).card = 5) := by
  obtain ⟨a, c, ha, hc, hr⟩ := h b
  have ne : a ≠ c := by
    intro eq
    have := eq ▸ hc
    rw [hr] at this
    contradiction
  exact ⟨a, c, ha, hc, fun p => card_of_cycle_at _ _
    (interfaceCycle_distinct k hk T b a c ne)
    (interfaceCycle_step k hk T b a c ha hc hr) p⟩

/-- The left cap interior follows its actual cyclic vertex coordinates. -/
theorem left_cap_face (i : Fin k) :
    ((literalClosed k hk T).faceOrbit
      (composeDartEquiv (.inl (.inl (.inl (i, true)))))).card = k := by
  let c : Fin k → (literalClosed k hk T).D := fun p =>
    composeDartEquiv (.inl (.inl (.inl (i + p, true))))
  have distinct : Function.Injective c := by
    intro p q eq
    have h := composeDartEquiv.injective eq
    simpa [c] using h
  have step : ∀ p, (literalClosed k hk T).phi (c p) = c (p + 1) := by
    intro p
    change capCoordinate k hk T (.inl (.inl ((i + p) + 1, true))) =
      capCoordinate k hk T (.inl (.inl (i + (p + 1), true)))
    rw [add_assoc]
  simpa [c] using card_of_cycle _ c distinct step

/-- The opposite cap rotation follows the reversed cyclic coordinates. -/
theorem right_cap_face (i : Fin k) :
    ((literalClosed k hk T).faceOrbit
      (composeDartEquiv (.inl (.inl (.inr (i, false)))))).card = k := by
  let c : Fin k → (literalClosed k hk T).D := fun p =>
    composeDartEquiv (.inl (.inl (.inr (i - p, false))))
  have distinct : Function.Injective c := by
    intro p q eq
    have h := composeDartEquiv.injective eq
    simpa [c] using h
  have step : ∀ p, (literalClosed k hk T).phi (c p) = c (p + 1) := by
    intro p
    change capCoordinate k hk T (.inl (.inr ((i - p) - 1, false))) =
      capCoordinate k hk T (.inl (.inr (i - (p + 1), false)))
    rw [sub_sub]
  simpa [c] using card_of_cycle _ c distinct step

/-- Literal internal readings retain exact length under the closing operation. -/
theorem hexagon_reading_face (H : HexagonReading k T) (p : Fin 6) :
    ((literalClosed k hk T).faceOrbit
      (composeDartEquiv (.inr (.inl (H.dart p))))).card = 6 := by
  let c : Fin 6 → (literalClosed k hk T).D := fun q =>
    composeDartEquiv (.inr (.inl (H.dart q)))
  have distinct : Function.Injective c :=
    composeDartEquiv.injective.comp (Sum.inr_injective.comp
      (Sum.inl_injective.comp H.distinct))
  have step : ∀ q, (literalClosed k hk T).phi (c q) = c (q + 1) := by
    intro q
    rw [show (literalClosed k hk T).phi (c q) =
      composeDartEquiv (.inr (openPhi (asOpen T) (.inl (H.dart q)))) from rfl,
      H.step]
  exact card_of_cycle_at _ c distinct step p

def boundaryPrevious : Fin k ⊕ Fin k → Fin k ⊕ Fin k
  | .inl i => .inl (i - 1)
  | .inr i => .inr (i + 1)

theorem boundary_next_previous (b : Fin k ⊕ Fin k) :
    boundaryNext k (boundaryPrevious k b) = b := by
  rcases b with i | i <;> simp [boundaryPrevious, boundaryNext]

theorem tube_port_face_five (h : BoundaryThree k T) (b : Fin k ⊕ Fin k) :
    ((literalClosed k hk T).faceOrbit (composeDartEquiv (.inr (.inr b)))).card = 5 := by
  obtain ⟨a, c, _, _, hf⟩ := interface_face_five k hk T h (boundaryPrevious k b)
  have hf' := hf 3
  change ((literalClosed k hk T).faceOrbit
    (composeDartEquiv (.inr (.inr (boundaryNext k (boundaryPrevious k b)))))).card = 5 at hf'
  rwa [boundary_next_previous] at hf'

theorem cap_port_face_five (h : BoundaryThree k T) (b : Fin k ⊕ Fin k) :
    ((literalClosed k hk T).faceOrbit (composeDartEquiv (.inl (.inr b)))).card = 5 := by
  obtain ⟨a, c, _, _, hf⟩ := interface_face_five k hk T h b
  exact hf 0

theorem cap_interface_edge_five (h : BoundaryThree k T) (b : Fin k ⊕ Fin k) :
    ((literalClosed k hk T).faceOrbit
      (composeDartEquiv (.inl (.inl (interfaceCapEdge k b))))).card = 5 := by
  obtain ⟨a, c, _, _, hf⟩ := interface_face_five k hk T h b
  exact hf 4

/-- The whole three-step arc, including its port, has pentagonal closed faces. -/
theorem boundary_arc_face_five (h : BoundaryThree k T) (b : Fin k ⊕ Fin k) (p : Fin 3) :
    ((literalClosed k hk T).faceOrbit (composeDartEquiv
      (.inr ((openPhi (asOpen T) ^ p.val) (.inr b))))).card = 5 := by
  obtain ⟨a, c, ha, hc, hf⟩ := interface_face_five k hk T h b
  fin_cases p <;> simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply]
  · exact tube_port_face_five k hk T h b
  · rw [ha]
    exact hf 1
  · rw [ha, hc]
    exact hf 2

/-- Every actual dart is covered by cap, boundary or internal cycle geometry. -/
theorem literal_face_lengths (boundary : BoundaryThree k T) (shape : OpenFaceShape k T)
    (d : (literalClosed k hk T).D) :
    ((literalClosed k hk T).faceOrbit d).card = k ∨
      ((literalClosed k hk T).faceOrbit d).card = 5 ∨
      ((literalClosed k hk T).faceOrbit d).card = 6 := by
  obtain ⟨x, rfl⟩ := composeDartEquiv.surjective d
  rcases x with ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i)) | x
  · exact Or.inr (Or.inl (by
      simpa [interfaceCapEdge] using cap_interface_edge_five k hk T boundary (.inl (i - 1))))
  · exact Or.inl (left_cap_face k hk T i)
  · exact Or.inl (right_cap_face k hk T i)
  · exact Or.inr (Or.inl (cap_interface_edge_five k hk T boundary (.inr i)))
  · exact Or.inr (Or.inl (cap_port_face_five k hk T boundary (.inl i)))
  · exact Or.inr (Or.inl (cap_port_face_five k hk T boundary (.inr i)))
  · rcases shape x with ⟨b, p, rfl⟩ | ⟨H, p, rfl⟩
    · exact Or.inr (Or.inl (boundary_arc_face_five k hk T boundary b p))
    · exact Or.inr (Or.inr (hexagon_reading_face k hk T H p))

end Literal

attribute [local instance] tubeVertexFintype tubeInteriorFintype

/-- Global short-face guards are outputs at every internal height and phase. -/
theorem map_short_faces (phase : Fin 5) (n : ℕ)
    (d : (map 5 (by omega) phase n).D) :
    ((map 5 (by omega) phase n).faceOrbit d).card = 5 ∨
      ((map 5 (by omega) phase n).faceOrbit d).card = 6 := by
  rcases literal_face_lengths 5 (by omega) (phasedTube 5 phase n)
      (phasedTube_boundary_three 5 phase n) (phasedTube_open_face_shape 5 phase n) d with
    h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- Both smaller maps independently inherit the geometric face guards. -/
theorem successive_short_faces (phase : Fin 5) (n : ℕ) :
    (∀ d : (map 5 (by omega) phase ((n + 2) + 2)).D,
      ((map 5 (by omega) phase ((n + 2) + 2)).faceOrbit d).card = 5 ∨
      ((map 5 (by omega) phase ((n + 2) + 2)).faceOrbit d).card = 6) ∧
    (∀ d : (map 5 (by omega) (phase + 1) (n + 2)).D,
      ((map 5 (by omega) (phase + 1) (n + 2)).faceOrbit d).card = 5 ∨
      ((map 5 (by omega) (phase + 1) (n + 2)).faceOrbit d).card = 6) ∧
    (∀ d : (map 5 (by omega) ((phase + 1) + 1) n).D,
      ((map 5 (by omega) ((phase + 1) + 1) n).faceOrbit d).card = 5 ∨
      ((map 5 (by omega) ((phase + 1) + 1) n).faceOrbit d).card = 6) :=
  ⟨map_short_faces phase ((n + 2) + 2),
    map_short_faces (phase + 1) (n + 2), map_short_faces ((phase + 1) + 1) n⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
