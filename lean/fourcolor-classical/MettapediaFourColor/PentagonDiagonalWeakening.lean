import FourColor.Color
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import Mettapedia.GraphTheory.Kempe.Symm
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Repair after weakening a triangulated pentagon

Removing an auxiliary diagonal that is a bridge in its two-colour graph
separates its endpoints into actual Kempe components. A switch on one side
can then free a colour for the pentagon. Acyclic source colourings supply
the bridge hypothesis without a colouring search. The surrounding graph
and the size of the selected component are unrestricted.

This is a conditional repair law, not a theorem that every strip reduction
supplies an acyclic source colouring. In particular, geometric occurrence
alone is not used to assert any choice of colouring or component.
-/

namespace FourColor.PentagonDiagonalWeakening

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type*} {S H : SimpleGraph V}

/-- The actual diagonal is a bridge in the graph on its endpoint colours.
Unrelated cycles, including cycles elsewhere in the same palette pair, are allowed. -/
def DiagonalBridge (C : S.Coloring Color) (u v : V) : Prop :=
  (C.bicoloredSubgraph (C u) (C v)).IsBridge
    s(⟨u, Or.inl rfl⟩, ⟨v, Or.inr rfl⟩)

theorem DiagonalBridge.of_acyclic (C : S.Coloring Color) (u v : V)
    (edge : S.Adj u v) (forest : (C.bicoloredSubgraph (C u) (C v)).IsAcyclic) :
    DiagonalBridge C u v :=
  (isAcyclic_iff_forall_adj_isBridge.mp forest) edge

theorem DiagonalBridge.labels (C : S.Coloring Color) (u v : V) (a b : Color)
    (hu : C u = a) (hv : C v = b) (bridge : DiagonalBridge C u v) :
    (C.bicoloredSubgraph a b).IsBridge s(⟨u, Or.inl hu⟩, ⟨v, Or.inr hv⟩) := by
  subst a
  subst b
  exact bridge

private theorem acyclic_labels (C : S.Coloring Color) (u v : V) (a b : Color)
    (hu : C u = a) (hv : C v = b) (forest : (C.bicoloredSubgraph a b).IsAcyclic) :
    (C.bicoloredSubgraph (C u) (C v)).IsAcyclic := by
  subst a
  subst b
  exact forest

/-- Removing a bichromatic bridge supplies actual component separation. -/
theorem separated_of_bridge (C : S.Coloring Color) (le : H ≤ S)
    (a b : Color) (u v : V)
    (hu : C u = a ∨ C u = b) (hv : C v = a ∨ C v = b)
    (removed : ¬ H.Adj u v)
    (bridge : (C.bicoloredSubgraph a b).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩)) :
    ¬ ((C.restrict le).bicoloredSubgraph a b).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  change ¬ (H.induce (C.bicoloredSet a b)).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let x : C.bicoloredSet a b := ⟨u, hu⟩
  let y : C.bicoloredSet a b := ⟨v, hv⟩
  have mono : H.induce (C.bicoloredSet a b) ≤
      (C.bicoloredSubgraph a b).deleteEdges {s(x, y)} := by
    intro i j hij
    change H.Adj i.val j.val at hij
    rw [deleteEdges_adj]
    refine ⟨le hij, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro same
    rcases Sym2.eq_iff.mp same with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact removed (by simpa only [hi, hj, x, y] using hij)
    · exact removed (by simpa only [hi, hj, x, y] using hij.symm)
  exact fun reach => (isBridge_iff.mp bridge) (reach.mono mono)

/-- The original forest criterion is a sufficient special case. -/
theorem separated_of_acyclic (C : S.Coloring Color) (le : H ≤ S)
    (a b : Color) (u v : V)
    (hu : C u = a ∨ C u = b) (hv : C v = a ∨ C v = b)
    (edge : S.Adj u v) (removed : ¬ H.Adj u v)
    (forest : (C.bicoloredSubgraph a b).IsAcyclic) :
    ¬ ((C.restrict le).bicoloredSubgraph a b).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  separated_of_bridge C le a b u v hu hv removed
    ((isAcyclic_iff_forall_adj_isBridge.mp forest) edge)

private theorem fixed_inactive (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (v : V)
    (ha : C v ≠ a) (hb : C v ≠ b) : C.swapOnKempeComponent a b K v = C v := by
  apply C.swapOnKempeComponent_apply_of_not_mem
  rintro ⟨hit, _⟩
  exact hit.elim ha hb

/-- One argument for arbitrary port sets: if the two endpoint colours are
unique on the retained interface, removing their bichromatic bridge frees
the second endpoint's old colour. The whole physical component is retained. -/
theorem release (C : S.Coloring Color) (le : H ≤ S) (ports : List V) (f e : V)
    (edge : S.Adj f e) (removed : ¬ H.Adj f e) (bridge : DiagonalBridge C f e)
    (onlyF : ∀ v ∈ ports, C v = C f → v = f)
    (onlyE : ∀ v ∈ ports, C v = C e → v = e) :
    ∃ D : H.Coloring Color, ∃ p : History (C.restrict le) D, p.length = 1 ∧
      (∀ v ∈ ports, C e ≠ D v) := by
  classical
  let old := C.restrict le
  have active : e ∈ old.bicoloredSet (C f) (C e) := Or.inr rfl
  let K := (old.bicoloredSubgraph (C f) (C e)).connectedComponentMk ⟨e, active⟩
  have absent : f ∉ old.kempeComponentSet (C f) (C e) K := by
    intro hit
    obtain ⟨_, reach⟩ := (old.mem_kempeComponentSet_mk_iff active).mp hit
    exact separated_of_bridge C le (C f) (C e) f e (Or.inl rfl) (Or.inr rfl)
      removed bridge reach
  let D := old.swapOnKempeComponent (C f) (C e) K
  refine ⟨D, .cons (.switch old (C f) (C e) K) (.refl _), rfl, ?_⟩
  intro v hv
  by_cases ve : v = e
  · subst v
    have de : D e = C f := by
      rw [old.swapOnKempeComponent_apply_of_mem (old.mem_kempeComponentSet_self active)]
      exact Equiv.swap_apply_right _ _
    rw [de]
    exact (C.valid edge).symm
  · by_cases vf : v = f
    · subst v
      rw [old.swapOnKempeComponent_apply_of_not_mem absent]
      exact (C.valid edge).symm
    · have first : old v ≠ C f := fun h => vf (onlyF v hv h)
      have second : old v ≠ C e := fun h => ve (onlyE v hv h)
      rw [fixed_inactive old (C f) (C e) K v first second]
      exact second.symm

/-- The first nontrivial pentagon case: the opposite guard uses the fourth
colour. Removing the other diagonal frees its endpoint's old colour. -/
theorem fourth_guard (π : Equiv.Perm Color) (C : S.Coloring Color) (le : H ≤ S)
    (f u d c z : V) (cf : C f = (π c0)) (cu : C u = (π c1)) (cd : C d = (π c2))
    (cc : C c = (π c1) ∨ C c = (π c3)) (cz : C z = (π c3))
    (fd : S.Adj f d) (removed : ¬ H.Adj f d)
    (bridge : DiagonalBridge C f d) :
    ∃ D : H.Coloring Color, ∃ p : History (C.restrict le) D, p.length ≤ 1 ∧
      (∀ v ∈ ([f, u, d, c, z] : List V), (π c2) ≠ D v) := by
  have onlyF : ∀ v ∈ ([f, u, d, c, z] : List V), C v = C f → v = f := by
    clear fd removed bridge le
    intro v hv h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals rcases cc with cc | cc <;> simp_all
  have onlyEnd : ∀ v ∈ ([f, u, d, c, z] : List V), C v = C d → v = d := by
    clear onlyF fd removed bridge le
    intro v hv h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals rcases cc with cc | cc <;> simp_all
  obtain ⟨D, p, length, missing⟩ := release C le [f, u, d, c, z] f d fd removed bridge onlyF onlyEnd
  refine ⟨D, p, length.le, ?_⟩
  intro v hv
  simpa only [cd] using missing v hv

/-- The remaining nontrivial case uses the other diagonal and colour pair. -/
theorem repeated_guard (π : Equiv.Perm Color) (C : S.Coloring Color) (le : H ≤ S)
    (f u d c z : V) (cf : C f = (π c0)) (cu : C u = (π c1)) (cd : C d = (π c2))
    (cc : C c = (π c3)) (cz : C z = (π c2))
    (fu : S.Adj f u) (removed : ¬ H.Adj f u)
    (bridge : DiagonalBridge C f u) :
    ∃ D : H.Coloring Color, ∃ p : History (C.restrict le) D, p.length ≤ 1 ∧
      (∀ v ∈ ([f, u, d, c, z] : List V), (π c1) ≠ D v) := by
  have onlyF : ∀ v ∈ ([f, u, d, c, z] : List V), C v = C f → v = f := by
    clear fu removed bridge le
    intro v hv h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals simp_all
  have onlyEnd : ∀ v ∈ ([f, u, d, c, z] : List V), C v = C u → v = u := by
    clear onlyF fu removed bridge le
    intro v hv h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals simp_all
  obtain ⟨D, p, length, missing⟩ := release C le [f, u, d, c, z] f u fu removed bridge onlyF onlyEnd
  refine ⟨D, p, length.le, ?_⟩
  intro v hv
  simpa only [cu] using missing v hv

/-- All four local palette cases share the same two bridge criteria. -/
theorem normalized_repair_of_bridges (π : Equiv.Perm Color)
    (C : S.Coloring Color) (le : H ≤ S)
    (f u d c z : V) (cf : C f = (π c0)) (cu : C u = (π c1)) (cd : C d = (π c2))
    (cc : C c = (π c1) ∨ C c = (π c3)) (cz : C z = (π c2) ∨ C z = (π c3))
    (fd : S.Adj f d) (fu : S.Adj f u)
    (removedFD : ¬ H.Adj f d) (removedFU : ¬ H.Adj f u)
    (bridgeFD : DiagonalBridge C f d) (bridgeFU : DiagonalBridge C f u) :
    ∃ D : H.Coloring Color, ∃ fresh : Color, (∃ p : History (C.restrict le) D, p.length ≤ 1) ∧
      (∀ v ∈ ([f, u, d, c, z] : List V), fresh ≠ D v) := by
  rcases cz with cz | cz
  · rcases cc with cc | cc
    · refine ⟨C.restrict le, (π c3), ⟨.refl _, Nat.zero_le 1⟩, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        change (π c3) ≠ C _ <;> simp_all
    · obtain ⟨D, p, short, missing⟩ := repeated_guard π C le f u d c z cf cu cd cc cz
        fu removedFU bridgeFU
      exact ⟨D, (π c1), ⟨p, short⟩, missing⟩
  · obtain ⟨D, p, short, missing⟩ := fourth_guard π C le f u d c z cf cu cd cc cz
      fd removedFD bridgeFD
    exact ⟨D, (π c2), ⟨p, short⟩, missing⟩

/-- Forests supply the bridge criteria while retaining the original API. -/
theorem normalized_repair (π : Equiv.Perm Color) (C : S.Coloring Color) (le : H ≤ S)
    (f u d c z : V) (cf : C f = π c0) (cu : C u = π c1) (cd : C d = π c2)
    (cc : C c = π c1 ∨ C c = π c3) (cz : C z = π c2 ∨ C z = π c3)
    (fd : S.Adj f d) (fu : S.Adj f u)
    (removedFD : ¬ H.Adj f d) (removedFU : ¬ H.Adj f u)
    (forest02 : (C.bicoloredSubgraph (π c0) (π c2)).IsAcyclic)
    (forest01 : (C.bicoloredSubgraph (π c0) (π c1)).IsAcyclic) :
    ∃ D : H.Coloring Color, ∃ fresh : Color, (∃ p : History (C.restrict le) D, p.length ≤ 1) ∧
      (∀ v ∈ ([f, u, d, c, z] : List V), fresh ≠ D v) :=
  normalized_repair_of_bridges π C le f u d c z cf cu cd cc cz fd fu removedFD removedFU
    (DiagonalBridge.of_acyclic C f d fd (acyclic_labels C f d _ _ cf cd forest02))
    (DiagonalBridge.of_acyclic C f u fu (acyclic_labels C f u _ _ cf cu forest01))

private def palette (a b c : Color) : Color → Color
  | c0 => a
  | c1 => b
  | c2 => c
  | c3 => a+b+c

private theorem palette_bijective : ∀ a b c : Color,
    a ≠ b → a ≠ c → b ≠ c → Function.Bijective (palette a b c) := by
  decide +kernel

/-- No palette choices are assumed: the source triangulation determines
the frame. Only the two relevant bichromatic forests are required. -/
theorem repair (C : S.Coloring Color) (le : H ≤ S) (f u d c z : V)
    (fu : S.Adj f u) (fd : S.Adj f d) (ud : S.Adj u d)
    (fc : S.Adj f c) (dc : S.Adj d c) (fz : S.Adj f z) (uz : S.Adj u z)
    (removedFD : ¬ H.Adj f d) (removedFU : ¬ H.Adj f u)
    (forestFD : (C.bicoloredSubgraph (C f) (C d)).IsAcyclic)
    (forestFU : (C.bicoloredSubgraph (C f) (C u)).IsAcyclic) :
    ∃ D : H.Coloring Color, ∃ fresh : Color, (∃ p : History (C.restrict le) D, p.length ≤ 1) ∧
      (∀ v ∈ ([f, u, d, c, z] : List V), fresh ≠ D v) := by
  let π : Equiv.Perm Color := Equiv.ofBijective (palette (C f) (C u) (C d))
    (palette_bijective _ _ _ (C.valid fu) (C.valid fd) (C.valid ud))
  have cf : C f = π c0 := rfl
  have cu : C u = π c1 := rfl
  have cd : C d = π c2 := rfl
  have cases (x : Color) : x = π c0 ∨ x = π c1 ∨ x = π c2 ∨ x = π c3 := by
    obtain ⟨x, rfl⟩ := π.surjective x
    cases x <;> simp
  have cc : C c = π c1 ∨ C c = π c3 := by
    rcases cases (C c) with h | h | h | h
    · exact (C.valid fc (cf.trans h.symm)).elim
    · exact Or.inl h
    · exact (C.valid dc (cd.trans h.symm)).elim
    · exact Or.inr h
  have cz : C z = π c2 ∨ C z = π c3 := by
    rcases cases (C z) with h | h | h | h
    · exact (C.valid fz (cf.trans h.symm)).elim
    · exact (C.valid uz (cu.trans h.symm)).elim
    · exact Or.inl h
    · exact Or.inr h
  exact normalized_repair π C le f u d c z cf cu cd cc cz fd fu removedFD removedFU
    forestFD forestFU

/-- Fill a face while retaining every vertex of the weakened graph. -/
def fill (G : SimpleGraph V) (ports : List V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => y ∈ ports
    | some x, none => x ∈ ports
    | none, none => False
  symm := ⟨by rintro (x | _) (y | _) h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl _ h⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ports : List V) :
    DecidableRel (fill G ports).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [fill] <;> infer_instance

def extend (C : H.Coloring Color) (ports : List V) (fresh : Color)
    (avoids : ∀ v ∈ ports, fresh ≠ C v) : (fill H ports).Coloring Color :=
  .mk (fun x => x.elim fresh C) (by
    rintro (_ | x) (_ | y) h
    · exact False.elim h
    · exact avoids y h
    · exact (avoids x h).symm
    · exact C.valid h)

/-- A single usable bichromatic bridge suffices. Both endpoint colours
are checked jointly on the full ordered interface; other cycles remain. -/
theorem reconstruct_of_bridge (C : S.Coloring Color) (le : H ≤ S)
    (ports : List V) (f e : V) (edge : S.Adj f e) (removed : ¬ H.Adj f e)
    (bridge : DiagonalBridge C f e)
    (onlyF : ∀ v ∈ ports, C v = C f → v = f)
    (onlyE : ∀ v ∈ ports, C v = C e → v = e) :
    ∃ D : H.Coloring Color, ∃ full : (fill H ports).Coloring Color,
    (∃ p : History (C.restrict le) D, p.length = 1) ∧ ∀ v, full (some v) = D v := by
  obtain ⟨D, p, length, missing⟩ := release C le ports f e edge removed bridge onlyF onlyE
  exact ⟨D, extend D ports (C e) missing, ⟨p, length⟩, fun _ => rfl⟩

/-- The partial history and its reconstructed colouring share the same
complete witness on the retained graph. -/
theorem reconstruct (C : S.Coloring Color) (le : H ≤ S) (f u d c z : V)
    (fu : S.Adj f u) (fd : S.Adj f d) (ud : S.Adj u d)
    (fc : S.Adj f c) (dc : S.Adj d c) (fz : S.Adj f z) (uz : S.Adj u z)
    (removedFD : ¬ H.Adj f d) (removedFU : ¬ H.Adj f u)
    (forestFD : (C.bicoloredSubgraph (C f) (C d)).IsAcyclic)
    (forestFU : (C.bicoloredSubgraph (C f) (C u)).IsAcyclic) :
    ∃ D : H.Coloring Color, ∃ full : (fill H [f, u, d, c, z]).Coloring Color,
    (∃ p : History (C.restrict le) D, p.length ≤ 1) ∧ ∀ v, full (some v) = D v := by
  obtain ⟨D, fresh, history, avoids⟩ := repair C le f u d c z fu fd ud fc dc fz uz
    removedFD removedFU forestFD forestFU
  exact ⟨D, extend D [f, u, d, c, z] fresh avoids, history, fun _ => rfl⟩

theorem strict_descent [Fintype V] : Fintype.card V < Fintype.card (Option V) := by
  simp

end FourColor.PentagonDiagonalWeakening
