import MettapediaFourColor.PentagonalConeColouring

/-!
# Exact strip reading and five neighbours of the conical apex

The seven-vertex end retains the complete old strip field, rather than
only its two rail colours. The graph includes all three edge directions
in all five sectors, with each shared ray represented once.
-/
namespace FourColor.PentagonalConeColouring
open TriangularColourFlux

private theorem small_index (n : ℕ) (small : n < 4) :
    index n = (⟨n,by omega⟩ : Fin 7) := by simp [index,small]

private theorem upper_checked : ∀ (mode : Bool) (i : Small) (j : Fin 4),
    pattern mode 0 i ⟨j.val,by omega⟩ =
      palette (JunctionStripPatterns.colour (state mode)
        (PeriodicTriangularStrip.index i.val) ⟨j.val+3,by omega⟩) := by decide +kernel

private theorem lower_checked : ∀ (mode : Bool) (i : Fin 4) (j : Small),
    pattern mode 4 ⟨i.val,by omega⟩ j =
      palette (JunctionStripPatterns.colour (state mode)
        (PeriodicTriangularStrip.index (i.val+j.val)) ⟨3-i.val,by omega⟩) := by decide +kernel

theorem upper_strip (mode : Bool) (i : ℕ) (j : Fin 4) :
    field mode 0 i j.val =
      palette (JunctionStripPatterns.colour (state mode)
        (PeriodicTriangularStrip.index i) ⟨j.val+3,by omega⟩) := by
  have same : PeriodicTriangularStrip.index (index i).val =
      PeriodicTriangularStrip.index i := Fin.ext (index_mod i)
  simpa only [field,small_index j.val j.isLt,same] using upper_checked mode (index i) j

theorem lower_strip (mode : Bool) (i : Fin 4) (j : ℕ) :
    field mode 4 i.val j =
      palette (JunctionStripPatterns.colour (state mode)
        (PeriodicTriangularStrip.index (i.val+j)) ⟨3-i.val,by omega⟩) := by
  have same : PeriodicTriangularStrip.index (i.val+(index j).val) =
      PeriodicTriangularStrip.index (i.val+j) := by
    apply Fin.ext
    change (i.val+(index j).val)%3=(i.val+j)%3
    calc
      (i.val+(index j).val)%3 = (i.val%3+(index j).val%3)%3 := Nat.add_mod _ _ _
      _ = (i.val%3+j%3)%3 := by rw [index_mod]
      _ = (i.val+j)%3 := (Nat.add_mod _ _ _).symm
  simpa only [field,small_index i.val i.isLt,same] using lower_checked mode i (index j)

/-- The transverse direction passes through both literal sectors. -/
def port (x : ℕ) (y : Fin 7) : Vertex :=
  if 3 ≤ y.val then site 0 x (y.val-3)
  else site 4 (3-y.val) (x-(3-y.val))

theorem port_contract (mode : Bool) (x : ℕ) (long : 3 ≤ x) (y : Fin 7) :
    value mode (port x y) =
      palette (JunctionStripPatterns.colour (state mode)
        (PeriodicTriangularStrip.index x) y) := by
  by_cases upper : 3 ≤ y.val
  · simp only [port,upper,ite_true,site_value]
    have h := upper_strip mode x (⟨y.val-3,by omega⟩ : Fin 4)
    have row : (⟨y.val-3+3,by omega⟩ : Fin 7) = y :=
      Fin.ext (by change y.val-3+3=y.val; omega)
    simpa only [row] using h
  · simp only [port,upper,ite_false,site_value]
    have h := lower_strip mode (⟨3-y.val,by omega⟩ : Fin 4) (x-(3-y.val))
    have sum : 3-y.val+(x-(3-y.val)) = x := by omega
    have row : (⟨3-(3-y.val),by omega⟩ : Fin 7) = y :=
      Fin.ext (by change 3-(3-y.val)=y.val; omega)
    simpa only [sum,row] using h

private theorem site_none (k : Sector) (i j : ℕ) :
    site k i j = none ↔ i=0 ∧ j=0 := by
  by_cases iz : i=0 <;> by_cases jz : j=0 <;> simp [site,iz,jz]

private theorem arc_apex {v w : Vertex} (edge : Arc v w) :
    (v=none → ∃ k : Sector, w=some (k,0,0)) ∧
    (w=none → ∃ k : Sector, v=some (k,0,0)) := by
  cases edge with
  | horizontal k i j =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := (site_none k i j).mp h
      exact ⟨k,rfl⟩
    · intro h
      have := (site_none k (i+1) j).mp h
      omega
  | vertical k i j =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := (site_none k i j).mp h
      exact ⟨k+1,rfl⟩
    · intro h
      have := (site_none k i (j+1)).mp h
      omega
  | diagonal k i j =>
    constructor
    · intro h
      have := (site_none k (i+1) j).mp h
      omega
    · intro h
      have := (site_none k i (j+1)).mp h
      omega

/-- No edge at the apex is omitted by the sector encoding. -/
theorem apex_neighbours (v : Vertex) :
    graph.Adj none v ↔ ∃ k : Sector, v=some (k,0,0) := by
  constructor
  · intro edge
    rcases edge with edge | edge
    · exact (arc_apex edge).1 rfl
    · exact (arc_apex edge).2 rfl
  · rintro ⟨k,rfl⟩
    exact Or.inl (Arc.horizontal k 0 0)

theorem neighbours_distinct :
    Function.Injective (fun k : Sector => (some (k,0,0) : Vertex)) := by
  intro a b same
  simpa using same

def ordinary (k : Sector) (i j : ℕ) : Colour :=
  ⟨(if k.val%2=0 then i+2*j else 2*i+j)%3,by omega⟩

private theorem ordinary_checked : ∀ (mode : Bool) (k : Sector) (i j : Small),
    (i ≠ 0 ∨ j ≠ 0) → (k = 0 → 3 ≤ j.val) → (k = 4 → 3 ≤ i.val) →
    pattern mode k i j = ordinary k i.val j.val := by decide +kernel

/-- Only the two-layer slit and the apex can change the source field. -/
theorem outside_slit (mode : Bool) (k : Sector) (i j : ℕ)
    (nonapex : i ≠ 0 ∨ j ≠ 0)
    (upper : k = 0 → 3 ≤ j) (lower : k = 4 → 3 ≤ i) :
    field mode k i j = ordinary k i j := by
  have zero (n : ℕ) : index n=0 ↔ n=0 := by
    constructor
    · intro h
      have same := congrArg Fin.val h
      simp only [index] at same
      split_ifs at same <;> omega
    · rintro rfl
      rfl
  have positive : index i≠0 ∨ index j≠0 := by
    rcases nonapex with nonzero | nonzero
    · exact Or.inl (fun h => nonzero ((zero i).mp h))
    · exact Or.inr (fun h => nonzero ((zero j).mp h))
  have large (n : ℕ) (h : 3 ≤ n) : 3 ≤ (index n).val := by
    simp only [index]
    split_ifs <;> omega
  have h := ordinary_checked mode k (index i) (index j) positive
    (fun h => large j (upper h)) (fun h => large i (lower h))
  change pattern mode k (index i) (index j) = ordinary k i j
  rw [h]
  apply Fin.ext
  unfold ordinary
  split_ifs
  · change ((index i).val+2*(index j).val)%3=(i+2*j)%3
    calc
      _ = ((index i).val%3+(2*(index j).val)%3)%3 := Nat.add_mod _ _ _
      _ = (i%3+(2*j)%3)%3 := by rw [Nat.mul_mod,index_mod,index_mod,← Nat.mul_mod]
      _ = _ := (Nat.add_mod _ _ _).symm
  · change (2*(index i).val+(index j).val)%3=(2*i+j)%3
    calc
      _ = ((2*(index i).val)%3+(index j).val%3)%3 := Nat.add_mod _ _ _
      _ = ((2*i)%3+j%3)%3 := by rw [Nat.mul_mod,index_mod,index_mod,← Nat.mul_mod]
      _ = _ := (Nat.add_mod _ _ _).symm

end FourColor.PentagonalConeColouring
