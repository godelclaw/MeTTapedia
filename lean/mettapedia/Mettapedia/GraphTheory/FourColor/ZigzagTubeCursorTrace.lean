import Mettapedia.GraphTheory.FourColor.ZigzagTubeFaceClassification

/-!
# Literal row traversals through every internal height

A traversal records its actual input, internal middle edge and output.
Serial extension preserves every old traversal, mates the last output to
the new ring's input, and creates a hexagonal face at that seam. Induction
retains the original ordered inputs and the exact final right ports.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

open GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open SerialTangleSmallCutTransfer TwoSidedBoundaryReindex

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] {V I : Type}

def provisionalAlpha (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) :
    Equiv.Perm (I ⊕ (Fin k ⊕ Fin k)) :=
  Equiv.sumCongr T.interiorAlpha (Equiv.refl _)

/-- Each crossing retains the actual internal edge traversed by the cursor. -/
structure CorridorTrace (T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (n : ℕ) where
  entry : ℕ → Fin k → I ⊕ (Fin k ⊕ Fin k)
  output : ℕ → Fin k → I ⊕ (Fin k ⊕ Fin k)
  terminal : Fin k → Fin k
  first : ∀ i, entry 0 i = .inr (.inl i)
  crossing : ∀ r, r ≤ n → ∀ i, ∃ a : I,
    T.rho (entry r i) = .inl a ∧
      T.rho (T.rho (.inl (T.interiorAlpha a))) = output r i
  matched : ∀ r, r < n → ∀ i,
    provisionalAlpha k T (output r i) = entry (r + 1) i
  hexagonal : ∀ r, r < n → ∀ i, ∃ H : HexagonReading k T, ∃ p : Fin 6,
    output r i = .inl (H.dart p)
  finish : ∀ i, output n i = .inr (.inr (terminal i))

section Extension
variable (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

private def oldDart (_T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (d : I ⊕ (Fin k ⊕ Fin k)) :
    SerialInterior k (I := I) (J := Dart k) ⊕ (Fin k ⊕ Fin k) :=
  serialDartEquiv (.inl d)

private def newDart (_T : TwoSidedOpenTangleData V I (Fin k) (Fin k)) (d : AllDart k) :
    SerialInterior k (I := I) (J := Dart k) ⊕ (Fin k ⊕ Fin k) :=
  serialDartEquiv (.inr d)

private theorem old_rho (d : I ⊕ (Fin k ⊕ Fin k)) :
    (T.serialCompose (ring k) (Equiv.refl _)).rho (oldDart k T d) =
      oldDart k T (T.rho d) := by
  change serialDartEquiv ((Equiv.sumCongr T.rho (ring k).rho)
    (serialDartEquiv.symm (serialDartEquiv (.inl d)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem old_alpha (d : I) :
    provisionalAlpha k (T.serialCompose (ring k) (Equiv.refl _))
      (oldDart k T (.inl d)) = oldDart k T (.inl (T.interiorAlpha d)) := rfl

private theorem seam_alpha (i : Fin k) :
    provisionalAlpha k (T.serialCompose (ring k) (Equiv.refl _))
      (oldDart k T (.inr (.inr i))) = newDart k T (.inr (.inl i)) := rfl

/-- Appending one literal ring preserves old crossings and supplies the new seam. -/
def CorridorTrace.append {n : ℕ} (R : CorridorTrace k T n)
    (boundary : BoundaryThree k T) :
    CorridorTrace k (T.serialCompose (ring k) (Equiv.refl _)) (n + 1) where
  entry r i := if r ≤ n then oldDart k T (R.entry r i)
    else newDart k T (.inr (.inl (R.terminal i)))
  output r i := if r ≤ n then oldDart k T (R.output r i)
    else .inr (.inr (R.terminal i))
  terminal := R.terminal
  first := by intro i; simp only [Nat.zero_le, ite_eq_left, R.first]; rfl
  crossing := by
    intro r hr i
    by_cases old : r ≤ n
    · obtain ⟨a, ha, hb⟩ := R.crossing r old i
      refine ⟨.inl (.inl a), ?_, ?_⟩
      · simp only [ite_eq_left old]
        rw [old_rho, ha]
        rfl
      · simp only [ite_eq_left old]
        change (T.serialCompose (ring k) (Equiv.refl _)).rho
          ((T.serialCompose (ring k) (Equiv.refl _)).rho
            (oldDart k T (.inl (T.interiorAlpha a)))) = _
        rw [old_rho, old_rho, hb]
    · have eq : r = n + 1 := by omega
      subst r
      simp only [show ¬ n + 1 ≤ n by omega]
      exact ⟨.inl (.inr (.inl (R.terminal i, false))), rfl, rfl⟩
  matched := by
    intro r hr i
    by_cases old : r < n
    · obtain ⟨H, p, hp⟩ := R.hexagonal r old i
      simp only [ite_eq_left (show r ≤ n by omega), ite_eq_left (show r + 1 ≤ n by omega)]
      rw [hp, old_alpha]
      have h := R.matched r old i
      rw [hp] at h
      exact congrArg (oldDart k T) h
    · have eq : r = n := by omega
      subst r
      simp only [ite_eq_left (show n ≤ n from le_rfl), ite_eq_right (show ¬ n + 1 ≤ n by omega)]
      rw [R.finish, seam_alpha]
  hexagonal := by
    intro r hr i
    by_cases old : r < n
    · obtain ⟨H, p, hp⟩ := R.hexagonal r old i
      refine ⟨H.left k (ring k), p, ?_⟩
      simp only [ite_eq_left (show r ≤ n by omega), hp]
      rfl
    · have eq : r = n := by omega
      subst r
      simp only [ite_eq_left (show n ≤ n from le_rfl), R.finish]
      exact serial_consumed_right_arc k T (ring k) boundary
        (ring_boundary_three k) (R.terminal i) 0
  finish := by
    intro i
    simp only [ite_eq_right (show ¬ n + 1 ≤ n by omega)]

end Extension

/-- A single ring has one traversal from every ordered input to its output. -/
def ring_trace : CorridorTrace k (ring k) 0 where
  entry _ i := .inr (.inl i)
  output _ i := .inr (.inr i)
  terminal := id
  first _ := rfl
  crossing := by intro r _ i; exact ⟨.inl (i, false), rfl, rfl⟩
  matched := by intro r hr; omega
  hexagonal := by intro r hr; omega
  finish _ := rfl

omit [NeZero k] in
private theorem trace_congr (T U : HiddenTangle (Fin k) (Fin k))
    (eq : T = U) (n : ℕ) :
    Nonempty (CorridorTrace k T.data n) ↔ Nonempty (CorridorTrace k U.data n) := by
  subst U
  rfl

/-- All internal heights have exact dart traversals, proved by serial induction. -/
theorem tube_trace (n : ℕ) : Nonempty (CorridorTrace k (tube k n).data n) := by
  induction n with
  | zero => exact ⟨ring_trace k⟩
  | succ n ih =>
    apply (trace_congr k _ _ (tube_succ k n) (n + 1)).mpr
    obtain ⟨R⟩ := ih
    exact ⟨R.append k (tube k n).data (tube_boundary_three k n)⟩

section Phase
variable (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

omit [NeZero k] in
private theorem rho_boundary_map (e : Equiv.Perm (Fin k ⊕ Fin k))
    (d : I ⊕ (Fin k ⊕ Fin k)) :
    T.rho (darts e d) = darts e ((reindex T e).rho d) := by
  change T.rho (darts e d) = darts e ((darts e).symm (T.rho (darts e d)))
  rw [Equiv.apply_symm_apply]

omit [NeZero k] in
private theorem alpha_boundary_map (e : Equiv.Perm (Fin k ⊕ Fin k))
    (d : I ⊕ (Fin k ⊕ Fin k)) :
    provisionalAlpha k T (darts e d) =
      darts e (provisionalAlpha k (reindex T e) d) := by
  cases d <;> rfl

/-- The same internal traversal survives every ordered attachment phase. -/
def CorridorTrace.phase {n : ℕ} (R : CorridorTrace k T n) (phase : Fin k) :
    CorridorTrace k (reindex T (phasePorts k phase)) n where
  entry r i := (darts (phasePorts k phase)).symm (R.entry r i)
  output r i := (darts (phasePorts k phase)).symm (R.output r i)
  terminal i := R.terminal i - phase
  first := by intro i; rw [R.first]; rfl
  crossing := by
    intro r hr i
    obtain ⟨a, ha, hb⟩ := R.crossing r hr i
    refine ⟨a, ?_, ?_⟩
    · apply (darts (phasePorts k phase)).injective
      rw [← rho_boundary_map, Equiv.apply_symm_apply, ha]
      rfl
    · apply (darts (phasePorts k phase)).injective
      rw [← rho_boundary_map, ← rho_boundary_map, Equiv.apply_symm_apply]
      exact hb
  matched := by
    intro r hr i
    apply (darts (phasePorts k phase)).injective
    rw [← alpha_boundary_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact R.matched r hr i
  hexagonal := by
    intro r hr i
    obtain ⟨H, p, hp⟩ := R.hexagonal r hr i
    refine ⟨H.reindex k (phasePorts k phase), p, ?_⟩
    rw [hp]
    rfl
  finish := by
    intro i
    apply (darts (phasePorts k phase)).injective
    rw [Equiv.apply_symm_apply, R.finish]
    change Sum.inr (Sum.inr (R.terminal i)) =
      Sum.inr (Sum.inr ((R.terminal i - phase) + phase))
    simp

end Phase

/-- The actual phased tube has every row traversal and every internal hexagon. -/
theorem phasedTube_trace (phase : Fin k) (n : ℕ) :
    Nonempty (CorridorTrace k (phasedTube k phase n) n) := by
  obtain ⟨R⟩ := tube_trace k n
  exact ⟨R.phase k (tube k n).data phase⟩

end
end Mettapedia.GraphTheory.FourColor.ZigzagRing
