import MettapediaFourColor.LocalMinimumWidth
import MettapediaFourColor.LocalMaximum

/-!
# A cyclic cover of a 38-vertex cubic map

The rows give the rotations of the base map, found using plantri
(Brinkmann and McKay). Cut along a path of length three in the dual.
Each cut edge is reconnected to the next sheet. The sheet permutation
can be arbitrary here. Transitivity will give connectedness.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev X := Fin 38

private def rotations (x : X) (j : Fin 3) : X :=
  ![![3,2,1],
    ![5,4,0],
    ![6,0,7],
    ![8,0,9],
    ![10,9,1],
    ![11,1,12],
    ![13,12,2],
    ![14,2,8],
    ![15,7,3],
    ![16,3,4],
    ![17,4,18],
    ![19,18,5],
    ![20,5,6],
    ![21,6,14],
    ![13,7,22],
    ![23,8,16],
    ![15,9,24],
    ![25,24,10],
    ![26,10,11],
    ![27,11,20],
    ![19,12,28],
    ![29,28,13],
    ![29,14,23],
    ![30,22,15],
    ![31,16,17],
    ![32,17,26],
    ![25,18,27],
    ![33,26,19],
    ![34,20,21],
    ![21,22,35],
    ![23,31,35],
    ![24,36,30],
    ![33,36,25],
    ![27,34,32],
    ![28,37,33],
    ![29,30,37],
    ![32,37,31],
    ![35,36,34]] x j

/-- Transpose the rotation table and read two decimal digits per
vertex. This gives constant-depth lookup for the finite proofs. -/
def port (x : X) (j : Fin 3) : X :=
  let column : ℕ := if j = 0 then
    3532292827332423213433253231302929192726251523132120191716151413111008060503
  else if j = 1 then
    3637303734363631222026181716221428121110240908070605180403070212010900000402
  else
    3431373332253035352119272617152313282011102416221406051804030802120109070001
  ⟨column / 100^x.val % 100 % 38,Nat.mod_lt _ (by decide)⟩

theorem rotation_table : ∀ x j, port x j = rotations x j := by decide +kernel

def near (x y : X) := y = port x 0 ∨ y = port x 1 ∨ y = port x 2
instance (x y : X) : Decidable (near x y) := by unfold near; infer_instance

def across (x y : X) := (x = 2 ∧ y = 0) ∨ (x = 7 ∧ y = 8) ∨ (x = 23 ∧ y = 15)
instance (x y : X) : Decidable (across x y) := by unfold across; infer_instance

set_option maxHeartbeats 1500000 in
-- All ordered pairs of vertices of the base graph.
theorem near_symm : ∀ x y, near x y → near y x := by decide +kernel
theorem no_loop : ∀ x, ¬near x x := by decide +kernel
theorem cross_once : ∀ x y, across x y → ¬across y x := by decide +kernel

variable {I : Type} (σ : Equiv.Perm I)

def jump (x y : X) : Equiv.Perm I :=
  if across x y then σ else if across y x then σ.symm else Equiv.refl I

theorem jump_rev (x y : X) : jump σ y x = (jump σ x y).symm := by
  by_cases a : across x y
  · simp [jump,a,cross_once x y a]
  by_cases b : across y x <;> simp [jump,a,b]

def graph : SimpleGraph (I × X) where
  Adj u v := near u.2 v.2 ∧ jump σ u.2 v.2 u.1 = v.1
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨a,b⟩
    change jump σ x y i = j at b
    subst j
    exact ⟨near_symm _ _ a,by simp [jump_rev σ y x]⟩⟩
  loopless := ⟨fun u a => no_loop _ a.1⟩

instance [DecidableEq I] : DecidableRel (graph σ).Adj :=
  fun u v => inferInstanceAs (Decidable (near u.2 v.2 ∧ jump σ u.2 v.2 u.1 = v.1))

def bit (w : ℕ) (x : X) : F2 := if w.testBit x.val then 1 else 0
def initial : I × X → F2 := fun z => bit 216749620878 z.2

def forcedPairs : Finset (X × X) :=
  {(2,7),(3,9),(11,19),(22,29),(25,26),(36,37)}

set_option maxHeartbeats 1500000 in
-- Compare all entries of the initial adjacency matrix.
theorem start_table : ∀ x y : X,
    (near x y ∧ bit 216749620878 x = bit 216749620878 y) ↔
      (x,y) ∈ forcedPairs ∨ (y,x) ∈ forcedPairs := by decide +kernel

theorem single_side : OneSide (graph σ) initial := by
  have t : ∀ x y, (x,y) ∈ forcedPairs ∨ (y,x) ∈ forcedPairs →
      bit 216749620878 x ≠ 0 := by decide +kernel
  exact fun _ _ e => t _ _ ((start_table _ _).mp ⟨e.1.1,e.2⟩)

/-- Move the seam to the other length-three path between the same hexagons.
All twelve pentagons are now internal to a sheet. -/
def moved (x : X) := x ∈ ([0,1,3,4,8,9,15,16] : List X)
instance (x : X) : Decidable (moved x) := by unfold moved; infer_instance

def mark (i : I) (x : X) : I × X := (if moved x then σ i else i, x)

theorem mark_inj {i j : I} {x y : X} (h : mark σ i x = mark σ j y) : i = j ∧ x = y := by
  obtain ⟨a,rfl⟩ := Prod.mk.inj h
  by_cases c : moved x
  · simp only [c, ↓reduceIte] at a
    exact ⟨σ.injective a,rfl⟩
  simp only [c, ↓reduceIte] at a
  exact ⟨a,rfl⟩

def rim : List (X × X) :=
  [(0,1),(0,2),(0,3),(1,4),(2,6),(2,7),(3,8),
    (3,9),(4,9),(5,11),(5,12),(6,13),(7,8),(7,14),
    (8,15),(9,16),(10,17),(10,18),(11,18),(11,19),(12,20),
    (13,14),(13,21),(14,22),(15,16),(17,25),(18,26),(19,20),
    (19,27),(21,29),(22,23),(22,29),(23,30),(25,26),(25,32),
    (26,27),(27,33),(29,35),(30,31),(30,35),(31,36),(32,33),
    (32,36),(33,34),(34,37),(35,37),(36,37)]

theorem rim_order : ∀ e ∈ rim, e.1 < e.2 := by decide +kernel

theorem internal {x y : X} (h : (x, y) ∈ rim) (i : I) :
    (graph σ).Adj (mark σ i x) (mark σ i y) := by
  have table : ∀ e ∈ rim, near e.1 e.2 ∧
      (across e.1 e.2 ∧ ¬moved e.1 ∧ moved e.2 ∨
       across e.2 e.1 ∧ moved e.1 ∧ ¬moved e.2 ∨
       ¬across e.1 e.2 ∧ ¬across e.2 e.1 ∧ (moved e.1 ↔ moved e.2)) := by decide +kernel
  obtain ⟨a,b⟩ := table _ h
  refine ⟨a,?_⟩
  change jump σ x y (if moved x then σ i else i) = if moved y then σ i else i
  dsimp only at b
  rcases b with ⟨c,d,e⟩ | ⟨c,d,e⟩ | ⟨c,d,e⟩
  · simp [jump,c,d,e]
  · simp [jump,c,d,e,cross_once y x c]
  · simp [jump,c,d,e]

end FourColor.Augment.Local.Crown
