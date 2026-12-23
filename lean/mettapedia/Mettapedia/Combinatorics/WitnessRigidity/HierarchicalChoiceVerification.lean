import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoicePositive
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceRecord

/-!
# Attaching a verification pass forces a complete reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}

variable {U : Set (X × Y)} {g : Y → X} {f : X → Y}

open Disclosure Disclosure.Strategy
variable {Z O : Type*}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {p : Strategy (X × Y) (X → Y)}


def graph (f : X → Y) : Finset (X × Y) := univ.image (fun x => (x,f x))

omit [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem mem_graph (f : X → Y) (x : X) (y : Y) : (x,y) ∈ graph f ↔ f x = y := by
  simp [graph]

def verify (d : X → X → P) (e : Y → Y → P) (f : X → Y) : Strategy (X × Y) Bool :=
  bind (fun b => .stop (decide (Solves d e b f))) (record (graph f).toList)

omit [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem verify_spec (d : X → X → P) (e : Y → Y → P) (b : X × Y → Bool) (f : X → Y) :
    run b (verify d e f) = ((graph f).toList,decide (Solves d e b f)) := by
  have hh (x : X) := (recorded (graph f).toList b).2 (x,f x)
    (mem_toList.mpr ((mem_graph f x _).mpr rfl))
  simp only [verify,run_bind,run,List.append_nil,(recorded _ b).1,Prod.mk.injEq,true_and]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [Solves,Rule,hh]

theorem forced (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (hp : Selects d e p) :
    ∃ b, feasible d e b ∧ ∀ x y, (run b p).2 x ≠ y → (x,y) ∈ (run b p).1 := by
  let q := bind (verify d e) p
  have ok (b) : (run b q).2 = true ↔ feasible d e b := by
    simp only [q,run_bind,verify_spec,decide_eq_true_eq]
    exact ⟨fun h => ⟨_,h⟩,hp b⟩
  obtain ⟨b,hb,h⟩ := evasive (once hd he hw) q (fun a => a = true) ok
  refine ⟨b,hb,?_⟩
  intro x y hn
  have hh := h (x,y)
  simp only [q,run_bind,verify_spec,List.mem_append,mem_toList,mem_graph] at hh
  exact hh.resolve_right hn

theorem reuse (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (hp : Selects d e p) :
    ∃ b, feasible d e b ∧ ∃ q, Selects d e q ∧ ∀ c, (run c q).1 = (run b p).1 := by
  obtain ⟨b,hb,h⟩ := forced hd he hw hp
  refine ⟨b,hb,(schedule _).mpr ((omission_graph hd he hw).mpr ?_)⟩
  exact ⟨_,(hp b hb).2,fun x y hn => Classical.byContradiction fun hh => hn (h x y hh)⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
