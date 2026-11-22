import MettapediaFourColor.ClosedFanRetainedHatQuotient

/-!
# Exterior triangles meeting an internal retained-hat cluster edge

Every internal edge touches a hub or a petal because the selected hats
are independent. Complete petal stars then force the third, exterior
vertex to be the retained tip or a free port. The final unmerged hat
cannot be the third vertex of such a triangle. This holds at every
positive paired width, without a rotation or colouring hypothesis.
-/
namespace FourColor.ClosedFanRetainedHatTriangles

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open ClosedFanRetainedHatQuotient

variable {k : ℕ} {W : Type*} {H : SimpleGraph W}
  (port : Fin (Size (k + 1)) → W) (injective : Function.Injective port)

abbrev Full := ClosedPairedFanConstant.graph (m := k + 1) (H := H) port

include injective in
private theorem hat_ne_tip (i : Fin (k + 1)) : port (hat i.castSucc) ≠ port tip := by
  intro same
  have equal := congrArg Fin.val (injective same)
  change 2 * i.val + 1 = 0 at equal
  omega

variable (independent : ∀ i j : Fin (k + 1),
  ¬ H.Adj (port (hat i.castSucc)) (port (hat j.castSucc)))

include injective independent in
theorem internal_petal (u t : Vertex W (k + 1))
    (hu : u ∈ cluster port) (ht : t ∈ cluster port) (edge : (Full (H := H) port).Adj u t) :
    ∃ p : Petal (k + 1), u = .inr (some p) ∨ t = .inr (some p) := by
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

include injective in
theorem final_hat_no_triangle (i : Fin (k + 1)) (last : i.val + 1 = k + 1)
    (t : Vertex W (k + 1)) (inside : t ∈ cluster port)
    (edge : (Full (H := H) port).Adj (.inr (some (i, true))) t)
    (outsideEdge : (Full (H := H) port).Adj t (.inl (port (hat i.succ)))) : False := by
  cases t with
  | inl w =>
    obtain ⟨j,rfl⟩ := inside
    rcases edge with same | same | ⟨_,same⟩
    · have equal := congrArg Fin.val (injective same)
      change 2 * j.val + 1 = 2 * (i.val + 1) + 1 at equal
      have := j.isLt
      omega
    · have equal := congrArg Fin.val (injective same)
      change 2 * j.val + 1 = 2 * i.val + 2 at equal
      omega
    · have equal := congrArg Fin.val (injective same)
      change 2 * j.val + 1 = 0 at equal
      omega
  | inr p =>
    cases p with
    | none =>
      rcases outsideEdge with same | same | same <;>
        have equal := congrArg Fin.val (injective same) <;>
        change 2 * (i.val + 1) + 1 = 0 at equal <;> omega
    | some p =>
      rcases p with ⟨j,b⟩
      cases b
      · rcases edge with equal | next
        · subst j
          rcases outsideEdge with same | same | ⟨_,same⟩
          · have equal := congrArg Fin.val (injective same)
            change 2 * (i.val + 1) + 1 = 2 * i.val + 1 at equal
            omega
          · have equal := congrArg Fin.val (injective same)
            change 2 * (i.val + 1) + 1 = 2 * i.val + 2 at equal
            omega
          · have equal := congrArg Fin.val (injective same)
            change 2 * (i.val + 1) + 1 = 0 at equal
            omega
        · have := j.isLt
          omega
      · exact edge.elim

include injective in
theorem of_petal (v : W) (outside : (.inl v : Vertex W (k + 1)) ∉ cluster port)
    (p : Petal (k + 1)) (t : Vertex W (k + 1)) (inside : t ∈ cluster port)
    (pv : (Full (H := H) port).Adj (.inr (some p)) (.inl v))
    (pt : (Full (H := H) port).Adj (.inr (some p)) t)
    (tv : (Full (H := H) port).Adj t (.inl v)) :
    v = port tip ∨ ∃ i : Fin (k + 1), v = port (free i) := by
  rcases p with ⟨i,b⟩
  cases b
  · rcases pv with same | same | ⟨_,same⟩
    · exact (outside ⟨i,same⟩).elim
    · exact Or.inr ⟨i,same⟩
    · exact Or.inl same
  · rcases pv with same | same | ⟨_,same⟩
    · subst v
      by_cases last : i.val + 1 = k + 1
      · exact (final_hat_no_triangle port injective i last t inside pt tv).elim
      · let j : Fin (k + 1) := ⟨i.val + 1,by have := i.isLt; omega⟩
        have index : j.castSucc = i.succ := Fin.ext rfl
        exact (outside ⟨j,congrArg port (congrArg hat index.symm)⟩).elim
    · exact Or.inr ⟨i,same⟩
    · exact Or.inl same

include injective independent in
theorem exterior_triangle (v u t : Vertex W (k + 1)) (outside : v ∉ cluster port)
    (hu : u ∈ cluster port) (ht : t ∈ cluster port)
    (uv : (Full (H := H) port).Adj u v) (tv : (Full (H := H) port).Adj t v)
    (ut : (Full (H := H) port).Adj u t) :
    v = .inl (port tip) ∨ ∃ i : Fin (k + 1), v = .inl (port (free i)) := by
  cases v with
  | inr p => exact (outside True.intro).elim
  | inl w =>
    obtain ⟨p,rfl | rfl⟩ := internal_petal port injective independent u t hu ht ut
    · rcases of_petal port injective w outside p t ht uv ut tv with same | ⟨i,same⟩
      · exact Or.inl (congrArg Sum.inl same)
      · exact Or.inr ⟨i,congrArg Sum.inl same⟩
    · rcases of_petal port injective w outside p u hu tv ut.symm uv with same | ⟨i,same⟩
      · exact Or.inl (congrArg Sum.inl same)
      · exact Or.inr ⟨i,congrArg Sum.inl same⟩

end FourColor.ClosedFanRetainedHatTriangles
