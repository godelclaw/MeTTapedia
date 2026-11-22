import MettapediaFourColor.ClosedElevenFanConnected
import MettapediaFourColor.ClosedPairedFanQuotient

/-!
# The complement of all six fan hats is connected

The two end hats each have one removed petal. The four middle hats each
have two facially consecutive removed petals. Surviving cyclic star arcs
therefore join the retained tip and all five free ports. Ambient
connectedness then joins every other surviving exterior vertex.
Only consecutive outer row edges are used; the end hats need not touch.
-/
namespace FourColor.SixTipFanConnected

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open ClosedPairedFanQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section

local instance {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    Fintype (G.neighborSet v) := Fintype.ofFinite _

variable {W : Type} {H : SimpleGraph W}
  (port : Fin 12 → W) (injective : Function.Injective port)

abbrev Full := ClosedPairedFanConstant.graph (m := 5) (H := H) port
abbrev Live := ↥((cluster (m := 5) port)ᶜ)
abbrev Remaining := (Full (H := H) port).induce (cluster (m := 5) port)ᶜ

def retained : Fin 6 → Fin 12 := ![0,2,4,6,8,10]

def retainedPort (i : Fin 6) : Live port := ⟨.inl (port (retained i)),by
  rintro ⟨j,same⟩
  have equal := congrArg Fin.val (injective same)
  change (retained i).val = 2 * j.val + 1 at equal
  have bound := j.isLt
  fin_cases i <;> norm_num [retained] at equal <;> omega⟩

def blocked : Fin 6 → List (Vertex W 5) :=
  ![[.inr (some (0,false))],
    [.inr (some (0,true)),.inr (some (1,false))],
    [.inr (some (1,true)),.inr (some (2,false))],
    [.inr (some (2,true)),.inr (some (3,false))],
    [.inr (some (3,true)),.inr (some (4,false))],
    [.inr (some (4,true))]]

variable (independent : ∀ i j : Fin 6,
  ¬ H.Adj (port (hat (m := 5) i)) (port (hat (m := 5) j)))

include injective independent in
theorem hat_cover (i : Fin 6) (v : Vertex W 5)
    (edge : (Full (H := H) port).Adj (.inl (port (hat (m := 5) i))) v) :
    v ∈ cluster (m := 5) port ↔ v ∈ blocked (W := W) i := by
  cases v with
  | inl w =>
    have outside : .inl w ∉ cluster (m := 5) port := by
      rintro ⟨j,rfl⟩
      exact independent i j edge
    simp only [outside,false_iff]
    fin_cases i <;> simp [blocked]
  | inr p =>
    change True ↔ _
    simp only [true_iff]
    cases p with
    | none =>
      change port (hat (m := 5) i) = port (tip (m := 5)) ∨
        port (hat (m := 5) i) = port (tip (m := 5)) ∨
        port (hat (m := 5) i) = port (tip (m := 5)) at edge
      rcases edge with same | same | same <;>
        have equal := congrArg Fin.val (injective same) <;>
        change 2 * i.val + 1 = 0 at equal <;> omega
    | some p =>
      rcases p with ⟨j,b⟩
      have relation : if b then i.val = j.val + 1 else i.val = j.val := by
        cases b
        · change port (hat (m := 5) i) = port (hat j.castSucc) ∨
            port (hat (m := 5) i) = port (free j) ∨
            (j.val = 0 ∧ port (hat (m := 5) i) = port (tip (m := 5))) at edge
          rcases edge with same | same | ⟨_,same⟩
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 2 * j.val + 1 at equal
            simpa only [Bool.false_eq_true,ite_false] using (by omega : i.val = j.val)
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 2 * j.val + 2 at equal
            omega
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 0 at equal
            omega
        · change port (hat (m := 5) i) = port (hat j.succ) ∨
            port (hat (m := 5) i) = port (free j) ∨
            (j.val + 1 = 5 ∧ port (hat (m := 5) i) = port (tip (m := 5))) at edge
          rcases edge with same | same | ⟨_,same⟩
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 2 * (j.val + 1) + 1 at equal
            simpa only [ite_true] using (by omega : i.val = j.val + 1)
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 2 * j.val + 2 at equal
            omega
          · have equal := congrArg Fin.val (injective same)
            change 2 * i.val + 1 = 0 at equal
            omega
      fin_cases i <;> fin_cases j <;> cases b
      all_goals norm_num at relation
      all_goals simp [blocked]

variable (data : Data (Full (H := H) port))
variable [Finite W] (tri : Triangular data) (cyclic : data.IsVertexwiseCyclic)

include injective independent tri cyclic in
theorem hat_paths (middle : ClosedElevenFanConnected.MiddleFacial port data)
    (i : Fin 6) (u v : Live port)
    (hu : (Full (H := H) port).Adj (.inl (port (hat (m := 5) i))) u.val)
    (hv : (Full (H := H) port).Adj (.inl (port (hat (m := 5) i))) v.val) :
    (Remaining (H := H) port).Reachable u v := by
  fin_cases i
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 1),.inr (some (0,false))),Or.inl rfl⟩
    apply RotationStarBypass.one data tri cyclic (cluster (m := 5) port) base _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 0 w edge
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 3),.inr (some (0,true))),Or.inl rfl⟩
    apply RotationStarBypass.two data tri cyclic (cluster (m := 5) port) base
      (.inr (some (1,false))) (middle 0) _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 1 w edge
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 5),.inr (some (1,true))),Or.inl rfl⟩
    apply RotationStarBypass.two data tri cyclic (cluster (m := 5) port) base
      (.inr (some (2,false))) (middle 1) _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 2 w edge
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 7),.inr (some (2,true))),Or.inl rfl⟩
    apply RotationStarBypass.two data tri cyclic (cluster (m := 5) port) base
      (.inr (some (3,false))) (middle 2) _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 3 w edge
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 9),.inr (some (3,true))),Or.inl rfl⟩
    apply RotationStarBypass.two data tri cyclic (cluster (m := 5) port) base
      (.inr (some (4,false))) (middle 3) _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 4 w edge
  · let base : (Full (H := H) port).Dart :=
      ⟨(.inl (port 11),.inr (some (4,true))),Or.inl rfl⟩
    apply RotationStarBypass.one data tri cyclic (cluster (m := 5) port) base _ u v hu hv
    intro w edge
    simpa [blocked,base] using hat_cover port injective independent 5 w edge

include injective independent tri cyclic in
theorem port_to_root (middle : ClosedElevenFanConnected.MiddleFacial port data)
    (edges : ∀ i j : Fin 11, i.val + 1 = j.val → H.Adj (port i.succ) (port j.succ))
    (first : H.Adj (port 0) (port 1)) (i : Fin 6) :
    (Remaining (H := H) port).Reachable (retainedPort port injective i)
      (retainedPort port injective 0) := by
  have initial := hat_paths port injective independent data tri cyclic middle 0
    (retainedPort port injective 1) (retainedPort port injective 0)
    (edges 0 1 rfl) first.symm
  have join1 := hat_paths port injective independent data tri cyclic middle 1
    (retainedPort port injective 2) (retainedPort port injective 1)
    (edges 2 3 rfl) (edges 1 2 rfl).symm
  have join2 := hat_paths port injective independent data tri cyclic middle 2
    (retainedPort port injective 3) (retainedPort port injective 2)
    (edges 4 5 rfl) (edges 3 4 rfl).symm
  have join3 := hat_paths port injective independent data tri cyclic middle 3
    (retainedPort port injective 4) (retainedPort port injective 3)
    (edges 6 7 rfl) (edges 5 6 rfl).symm
  have join4 := hat_paths port injective independent data tri cyclic middle 4
    (retainedPort port injective 5) (retainedPort port injective 4)
    (edges 8 9 rfl) (edges 7 8 rfl).symm
  fin_cases i
  · exact .refl _
  · exact initial
  · exact join1.trans (initial)
  · exact join2.trans (join1.trans (initial))
  · exact join3.trans (join2.trans (join1.trans (initial)))
  · exact join4.trans (join3.trans (join2.trans (join1.trans (initial))))

include injective independent tri cyclic in
theorem connected (ambient : (Full (H := H) port).Connected)
    (middle : ClosedElevenFanConnected.MiddleFacial port data)
    (edges : ∀ i j : Fin 11, i.val + 1 = j.val → H.Adj (port i.succ) (port j.succ))
    (first : H.Adj (port 0) (port 1)) (last : H.Adj (port 0) (port 11)) :
    (Remaining (H := H) port).Connected := by
  apply ConnectedRegionBoundary.connected (Full (H := H) port) (cluster (m := 5) port)ᶜ
    (retainedPort port injective 0) ambient
  intro u dead v edge
  have inside : u ∈ cluster (m := 5) port := by
    by_contra h
    exact dead h
  rcases v with ⟨v,hv⟩
  cases v with
  | inr p => exact (hv True.intro).elim
  | inl w =>
    cases u with
    | inl z =>
      obtain ⟨i,rfl⟩ := inside
      let anchor : Fin 6 := ⟨(i.val + 1) % 6,Nat.mod_lt _ (by decide)⟩
      have anchor_edge : (Full (H := H) port).Adj
          (.inl (port (hat (m := 5) i)))
          (retainedPort port injective anchor).val := by
        fin_cases i
        · exact edges 0 1 rfl
        · exact edges 2 3 rfl
        · exact edges 4 5 rfl
        · exact edges 6 7 rfl
        · exact edges 8 9 rfl
        · exact last.symm
      exact (hat_paths port injective independent data tri cyclic middle i ⟨.inl w,hv⟩
        (retainedPort port injective anchor) edge anchor_edge).trans
        (port_to_root port injective independent data tri cyclic middle edges first anchor)
    | inr p =>
      cases p with
      | none =>
        rcases edge with rfl | rfl | rfl <;>
          exact port_to_root port injective independent data tri cyclic middle edges first 0
      | some p =>
        rcases p with ⟨i,b⟩
        fin_cases i <;> cases b <;>
          rcases edge with rfl | rfl | ⟨_,rfl⟩
        all_goals first
          | exact (hv ⟨0,rfl⟩).elim
          | exact (hv ⟨1,rfl⟩).elim
          | exact (hv ⟨2,rfl⟩).elim
          | exact (hv ⟨3,rfl⟩).elim
          | exact (hv ⟨4,rfl⟩).elim
          | exact (hv ⟨5,rfl⟩).elim
          | exact port_to_root port injective independent data tri cyclic middle edges first 0
          | exact port_to_root port injective independent data tri cyclic middle edges first 1
          | exact port_to_root port injective independent data tri cyclic middle edges first 2
          | exact port_to_root port injective independent data tri cyclic middle edges first 3
          | exact port_to_root port injective independent data tri cyclic middle edges first 4
          | exact port_to_root port injective independent data tri cyclic middle edges first 5


end
end FourColor.SixTipFanConnected
