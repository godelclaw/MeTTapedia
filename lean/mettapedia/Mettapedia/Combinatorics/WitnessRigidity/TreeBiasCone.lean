import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasRoot

/-!
# Which exterior conditions can affect a comparison?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

noncomputable def children (G : Net V) (u v : V) := (G.adj v).erase u

/-- At most n further edges with no immediate return. -/
inductive Cone (G : Net V) : V → V → ℕ → V → Prop
  | here {u v n} : Cone G u v n v
  | next {u v n w z} : w ∈ children G u v → Cone G v w n z → Cone G u v (n+1) z

def Clear (G : Net V) (n : ℕ) :=
  ∀ u v, u ∈ G.adj v → ¬Cone G u v n u

structure Cavity (G H : Net V) (P : Family V) (n : ℕ) (u v : V) : Prop where
  edge : u ∈ G.adj v
  sub : H ≤ G
  cut : u ∉ H.adj v
  clean : ∀ z, Cone G u v n z → Free P z

variable {P : Family V} {G H : Net V} {u v w z : V}

theorem Cone.extend (h : Cone G u v n z) (le : n ≤ k) : Cone G u v k z := by
  induction h generalizing k with
  | here => exact .here
  | next e _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .next e (ih (by omega))

theorem Clear.shorter (g : Clear G n) (le : k ≤ n) : Clear G k :=
  fun i j e h => g i j e (h.extend le)

theorem Cavity.smaller (h : Cavity G H P n u v) (le : k ≤ n) : Cavity G H P k u v :=
  {h with clean := fun i r => h.clean i (r.extend le)}

theorem Cavity.forward (h : Cavity G H P n u v) : H.adj v ⊆ children G u v := by
  apply subset_erase.mpr
  exact ⟨h.sub v,h.cut⟩

theorem Cavity.free (h : Cavity G H P n u v) : Free P v := h.clean v .here

theorem Cavity.down (h : Cavity G H P (n+1) u v) (e : w ∈ H.adj v) :
    Cavity G (H.drop v) P n v w :=
  ⟨G.rev (h.sub v e),fun i => (H.drop_le v i).trans (h.sub i),H.forget v w,
    fun z r => h.clean z (.next (h.forward e) r)⟩

theorem Cavity.side (h : Cavity G H P (n+1) u v) (g : Clear G (n+1))
    (e : w ∈ H.adj v) (x : V → Colour) :
    Cavity G (H.drop v) (ban P ((H.adj v).erase w) x) n v w := by
  refine ⟨(h.down e).edge,(h.down e).sub,(h.down e).cut,fun z r =>
    ((h.down e).clean z r).ban ?_ x⟩
  intro mem
  obtain ⟨ne,adj⟩ := mem_erase.mp mem
  exact g z v (h.sub v adj) (.next (mem_erase.mpr ⟨ne.symm,h.sub v e⟩) r)

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
