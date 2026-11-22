import MettapediaFourColor.ClosedPairedFanQuotient

/-!
# Exterior triangles meeting an internal all-hat fan edge

Independence of the selected hats forces every internal cluster edge to
touch a petal. A petal's exterior neighbours are its selected hat, a free
port and possibly the retained tip. Hence only the tip and free ports can
be exterior corners of a collapsed triangle, at every paired width.
-/
namespace FourColor.ClosedFanAllHatTriangles

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open ClosedPairedFanQuotient

variable {m : ℕ} {W : Type*} {H : SimpleGraph W}
  (port : Fin (Size m) → W) (injective : Function.Injective port)

abbrev Full := ClosedPairedFanConstant.graph (m := m) (H := H) port

include injective in
private theorem hat_ne_tip (i : Fin (m + 1)) : port (hat i) ≠ port tip := by
  intro same
  have equal := congrArg Fin.val (injective same)
  change 2 * i.val + 1 = 0 at equal
  omega

variable (independent : ∀ i j : Fin (m + 1),
  ¬ H.Adj (port (hat i)) (port (hat j)))

include injective independent in
theorem internal_petal (u t : Vertex W m)
    (hu : u ∈ cluster port) (ht : t ∈ cluster port) (edge : (Full (H := H) port).Adj u t) :
    ∃ p : Petal m, u = .inr (some p) ∨ t = .inr (some p) := by
  cases u with
  | inl w =>
    obtain ⟨i,rfl⟩ := hu
    cases t with
    | inl z =>
      obtain ⟨j,rfl⟩ := ht
      exact (independent i j edge).elim
    | inr p =>
      cases p with
      | none =>
        rcases edge with same | same | same <;>
          exact (hat_ne_tip port injective i same).elim
      | some p => exact ⟨p,Or.inr rfl⟩
  | inr p =>
    cases p with
    | some p => exact ⟨p,Or.inl rfl⟩
    | none =>
      cases t with
      | inl z =>
        obtain ⟨i,rfl⟩ := ht
        rcases edge with same | same | same <;>
          exact (hat_ne_tip port injective i same).elim
      | inr p =>
        cases p with
        | none => exact edge.elim
        | some p => exact ⟨p,Or.inr rfl⟩

theorem of_petal (v : W) (outside : (.inl v : Vertex W m) ∉ cluster port)
    (p : Petal m) (edge : (Full (H := H) port).Adj (.inr (some p)) (.inl v)) :
    v = port tip ∨ ∃ i : Fin m, v = port (free i) := by
  rcases p with ⟨i,b⟩
  cases b
  · rcases edge with same | same | ⟨_,same⟩
    · exact (outside ⟨i.castSucc,same⟩).elim
    · exact Or.inr ⟨i,same⟩
    · exact Or.inl same
  · rcases edge with same | same | ⟨_,same⟩
    · exact (outside ⟨i.succ,same⟩).elim
    · exact Or.inr ⟨i,same⟩
    · exact Or.inl same

include injective independent in
theorem exterior_triangle (v u t : Vertex W m) (outside : v ∉ cluster port)
    (hu : u ∈ cluster port) (ht : t ∈ cluster port)
    (uv : (Full (H := H) port).Adj u v) (tv : (Full (H := H) port).Adj t v)
    (ut : (Full (H := H) port).Adj u t) :
    v = .inl (port tip) ∨ ∃ i : Fin m, v = .inl (port (free i)) := by
  cases v with
  | inr p => exact (outside True.intro).elim
  | inl w =>
    obtain ⟨p,rfl | rfl⟩ := internal_petal port injective independent u t hu ht ut
    · rcases of_petal port w outside p uv with same | ⟨i,same⟩
      · exact Or.inl (congrArg Sum.inl same)
      · exact Or.inr ⟨i,congrArg Sum.inl same⟩
    · rcases of_petal port w outside p tv with same | ⟨i,same⟩
      · exact Or.inl (congrArg Sum.inl same)
      · exact Or.inr ⟨i,congrArg Sum.inl same⟩

end FourColor.ClosedFanAllHatTriangles
