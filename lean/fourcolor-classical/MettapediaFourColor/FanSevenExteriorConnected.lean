import MettapediaFourColor.FanSevenQuotient
import MettapediaFourColor.RotationStarBypass
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# Geometric connectedness of the surviving fan exterior

Each end hat has one removed neighbour. The middle hat has two, forming
an actual facial corner. Their exposed cyclic star arcs connect all five
surviving boundary ports. Every edge leaving the contracted region reaches
those ports through one of these arcs, so ambient connectedness supplies
connectedness of the entire complement. No colouring is used.
-/

namespace FourColor.FanSevenExteriorConnected

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open FanSevenQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section

local instance {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Fintype (G.neighborSet v) := Fintype.ofFinite _

variable {W : Type} {H : SimpleGraph W}
  (port : Fin 8 → W) (injective : Function.Injective port)

abbrev Live := ↥((cluster port)ᶜ)
abbrev Remaining := (Full (H := H) port).induce (cluster port)ᶜ

def retained : Fin 5 → Fin 8 := ![0,1,2,4,6]
def anchor : Fin 3 → Fin 5 := ![2,3,0]

def retainedPort (i : Fin 5) : Live port := ⟨.inl (port (retained i)),by
  change .inl (port (retained i)) ∉ cluster port
  rw [port_inside_iff port injective]
  fin_cases i <;> decide⟩

def blocked : Fin 3 → List (Vertex W 2) :=
  ![[.inr (some (0,false))],
    [.inr (some (0,true)),.inr (some (1,false))],
    [.inr (some (1,true))]]

variable (independent : ∀ i j : Fin 3, ¬ H.Adj (port (hats i)) (port (hats j)))

include injective independent in
theorem hat_cover (i : Fin 3) (v : Vertex W 2)
    (edge : (Full (H := H) port).Adj (.inl (port (hats i))) v) :
    v ∈ cluster port ↔ v ∈ blocked (W := W) i := by
  cases v with
  | inl w =>
    have outside : .inl w ∉ cluster port := by
      rintro ⟨j,rfl⟩
      exact independent i j edge
    simp only [outside,false_iff]
    fin_cases i <;> simp [blocked]
  | inr p =>
    change True ↔ _
    simp only [true_iff]
    fin_cases i <;> rcases p with (_ | ⟨j,b⟩) <;>
      (try fin_cases j) <;> (try cases b) <;>
      simp_all [Full,graph,target,attachments,blocked,hats,frees,injective.eq_iff]

variable (data : Data (Full (H := H) port))

def MiddleFacial : Prop :=
  Corner data (.inl (port 5)) (.inr (some (0,true))) (.inr (some (1,false))) ∨
    Corner data (.inl (port 5)) (.inr (some (1,false))) (.inr (some (0,true)))

/-- Native minimal-counterexample geometry supplies this all-triangles
facial law; only the specified middle triangle is consumed here. -/
theorem middle_of_facial
    (facial : ∀ {a b c : Vertex W 2}, (Full (H := H) port).Adj a b →
      (Full (H := H) port).Adj b c → (Full (H := H) port).Adj c a →
      Corner data a b c ∨ Corner data a c b) : MiddleFacial port data :=
  facial (a := .inl (port 5)) (b := .inr (some (0,true)))
    (c := .inr (some (1,false))) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)

variable [Finite W] (tri : Triangular data) (cyclic : data.IsVertexwiseCyclic)

include injective independent tri cyclic in
/-- The paths are in the same actual complement for both orientations. -/
theorem hat_paths (middle : MiddleFacial port data) (i : Fin 3) (u v : Live port)
    (hu : (Full (H := H) port).Adj (.inl (port (hats i))) u.val)
    (hv : (Full (H := H) port).Adj (.inl (port (hats i))) v.val) :
    (Remaining (H := H) port).Reachable u v := by
  fin_cases i
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 3),.inr (some (0,false))),Or.inl rfl⟩
    apply RotationStarBypass.one data tri cyclic (cluster port) base _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 0 w edge
  · have cover (w : Vertex W 2)
        (edge : (Full (H := H) port).Adj (.inl (port 5)) w) :
        w ∈ cluster port ↔ w = .inr (some (0,true)) ∨ w = .inr (some (1,false)) := by
      simpa [blocked] using hat_cover port injective independent 1 w edge
    rcases middle with first | second
    · let base : (Full (H := H) port).Dart :=
        ⟨(.inl (port 5),.inr (some (1,false))),Or.inl rfl⟩
      apply RotationStarBypass.two data tri cyclic (cluster port) base
        (.inr (some (0,true))) first _ u v hu hv
      intro w edge
      simpa only [base,or_comm] using cover w edge
    · let base : (Full (H := H) port).Dart :=
        ⟨(.inl (port 5),.inr (some (0,true))),Or.inl rfl⟩
      exact RotationStarBypass.two data tri cyclic (cluster port) base
        (.inr (some (1,false))) second cover u v hu hv
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 7),.inr (some (1,true))),Or.inl rfl⟩
    apply RotationStarBypass.one data tri cyclic (cluster port) base _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 2 w edge

include injective independent tri cyclic in
theorem port_to_root (middle : MiddleFacial port data)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) (i : Fin 5) :
    (Remaining (H := H) port).Reachable (retainedPort port injective i)
      (retainedPort port injective 0) := by
  have first : (Remaining (H := H) port).Adj
      (retainedPort port injective 0) (retainedPort port injective 1) := edges 0
  have second : (Remaining (H := H) port).Adj
      (retainedPort port injective 1) (retainedPort port injective 2) := edges 1
  have left := hat_paths port injective independent data tri cyclic middle 0
    (retainedPort port injective 3) (retainedPort port injective 2)
    (edges 3) (edges 2).symm
  have right := hat_paths port injective independent data tri cyclic middle 1
    (retainedPort port injective 4) (retainedPort port injective 3)
    (edges 5) (edges 4).symm
  fin_cases i
  · exact .refl _
  · exact first.symm.reachable
  · exact second.symm.reachable.trans first.symm.reachable
  · exact left.trans (second.symm.reachable.trans first.symm.reachable)
  · exact right.trans (left.trans (second.symm.reachable.trans first.symm.reachable))

include injective independent tri cyclic in
/-- The whole complement is supplied by geometric star paths, with no
connected-complement or colouring-choice premise. -/
theorem connected (ambient : (Full (H := H) port).Connected)
    (middle : MiddleFacial port data)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) :
    (Remaining (H := H) port).Connected := by
  apply ConnectedRegionBoundary.connected (Full (H := H) port) (cluster port)ᶜ
    (retainedPort port injective 0) ambient
  intro u dead v edge
  have inside : u ∈ cluster port := by
    by_contra h
    exact dead h
  rcases v with ⟨v,hv⟩
  cases v with
  | inr p => exact (hv True.intro).elim
  | inl w =>
    cases u with
    | inl z =>
      obtain ⟨i,rfl⟩ := inside
      have anchor_edge : (Full (H := H) port).Adj (.inl (port (hats i)))
          (retainedPort port injective (anchor i)).val := by
        fin_cases i
        · exact (edges 2).symm
        · exact (edges 4).symm
        · exact edges 7
      exact (hat_paths port injective independent data tri cyclic middle i ⟨.inl w,hv⟩
        (retainedPort port injective (anchor i)) edge anchor_edge).trans
        (port_to_root port injective independent data tri cyclic middle edges (anchor i))
    | inr p =>
      cases p with
      | none =>
        rcases edge with rfl | rfl | rfl
        · exact port_to_root port injective independent data tri cyclic middle edges 0
        · exact port_to_root port injective independent data tri cyclic middle edges 1
        · exact port_to_root port injective independent data tri cyclic middle edges 2
      | some p =>
        rcases p with ⟨i,b⟩
        fin_cases i <;> cases b <;>
          rcases edge with rfl | rfl | ⟨_,rfl⟩
        all_goals first
          | exact (hv (hat_inside port 0)).elim
          | exact (hv (hat_inside port 1)).elim
          | exact (hv (hat_inside port 2)).elim
          | exact port_to_root port injective independent data tri cyclic middle edges 0
          | exact port_to_root port injective independent data tri cyclic middle edges 2
          | exact port_to_root port injective independent data tri cyclic middle edges 3
          | exact port_to_root port injective independent data tri cyclic middle edges 4

end
end FourColor.FanSevenExteriorConnected
