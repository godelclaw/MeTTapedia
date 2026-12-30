import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorCompletion

/-!
# Monitoring an arbitrary second predicate during a free computation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

variable [Fintype I] {A T : Finset (Node I)}

def liftOp (op : Prop → Prop → Prop) (f g : Test I) : Test I :=
  fun x => op (f x) (g x)

def productSet (op : Prop → Prop → Prop) (T : Finset (Node I)) (g : Test I) :=
  T.biUnion fun a => (menu g a.2).image (liftOp op a.1)

variable {op : Prop → Prop → Prop} {a : Node I} {w h : Test I}

theorem member : w ∈ productSet op T g ↔
    ∃ a ∈ T, ∃ h ∈ sections g a.2, liftOp op a.1 h = w := by
  simp only [productSet,mem_biUnion,mem_image,mem_menu]

theorem root (hd : Diagram T f) (op : Prop → Prop → Prop) (g : Test I) :
    liftOp op f g ∈ productSet op T g :=
  member.mpr ⟨_,hd.root,_,top g,rfl⟩

omit [Fintype I] in
theorem combine (op : Prop → Prop → Prop) (hf : Flat f) (hg : Flat g) :
    Flat (liftOp op f g) := by
  intro x y he
  unfold liftOp at he ⊢
  rwa [propext (Iff.intro (hf y x) (hf x y)),propext (Iff.intro (hg y x) (hg x y))]

theorem choose_split (hd : Diagram T f) (ha : a ∈ T) (hh : h ∈ sections g a.2)
    (hn : ¬ Flat (liftOp op a.1 h)) :
    ∃ i, Essential (liftOp op a.1 h) i ∧
      ∀ d, fixBit (liftOp op a.1 h) i d ∈ productSet op T g := by
  generalize he : a.2 = U
  induction U using Finset.strongInductionOn generalizing a h with
  | _ U ih =>
    rcases hd.step a ha with ⟨hu,hf⟩|⟨i,hi,hs⟩
    · rw [hu] at hh
      exact (hn (combine op hf (leaf hh))).elim
    by_cases hf : Essential (liftOp op a.1 h) i
    · exact ⟨i,hf,fun d => member.mpr ⟨_,hs d,_,next hh hi d,rfl⟩⟩
    have hu := erase_ssubset hi
    rw [← he] at ih
    have hk : liftOp op (fixBit a.1 i false) (fixBit h i false) =
        liftOp op a.1 h := ignore hf false
    have ht := ih _ hu (hs false) (next hh hi false)
      (by change ¬ Flat (liftOp op (fixBit a.1 i false) _); rwa [hk]) rfl
    simp only [hk] at ht
    exact ht

theorem Diagram.closed (hd : Diagram T f) (op : Prop → Prop → Prop) (g : Test I) :
    Closed (↑(productSet op T g) : Set (Test I)) := by
  intro w hw hn
  obtain ⟨a,ha,h,hh,rfl⟩ := member.mp hw
  exact choose_split hd ha hh hn
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
