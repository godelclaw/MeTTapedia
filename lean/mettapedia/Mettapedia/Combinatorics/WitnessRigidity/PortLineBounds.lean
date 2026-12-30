import Mettapedia.Combinatorics.WitnessRigidity.PortLinePhysical

/-!
# Visible auxiliaries, projected measurements and ambiguity at fixed physical size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF BinaryLock FiniteCoupling SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I K Q V H : Type} [Fintype I] [Fintype K] {G : I → I → Prop}
variable {s : Slots I I 100} {side : I → Bool} {l : ℕ}

def Demands (G : I → I → Prop) (s : Slots I I 100) (l : ℕ)
    (ok : Grid (Site I 100) (Fields I) → K → Prop)
    (yes : (I → Byte) → K → Prop) :=
  ∃ d : I → Byte, (∀ x, models (grid s d x) (wire s d)) ∧
    ∀ (H : Type) [Fintype H] (e : Site I 100 ↪ Bits H)
      (Q : Type) [Fintype Q] (M : Machine (Positions I H) Q) (out : Q → K),
      (∀ x, Legal G x ∨ ¬ Allowed G x →
        Returns M out (pack e (grid s d x)) (ok (grid s d x))) →
      let P := relabel M (yes d ∘ out)
      Costly (wiring e (base s d) none (pin d)) P l ∧
        (Free M → 2^(3*l+1) < Fintype.card Q)

omit [Fintype K] in
theorem Panel.apply {ok : Grid (Site I 100) (Fields I) → K → Prop}
    {yes : (I → Byte) → K → Prop} (hg : Panel G side s l)
    (d : I → Byte) (hd : Separates (fun x => ok (grid s d x)) (yes d) (Legal G) (Allowed G)) :
    Demands G s l ok yes := by
  refine ⟨d,satisfiable s d,?_⟩
  intro H _ e Q _ M out hr
  let p := wiring e (base s d) none (pin d)
  have he : Solves G p (relabel M (yes d ∘ out)) := by
    refine solves (out := out) hd ?_
    intro x hx
    unfold p
    rw [realize]
    exact hr x hx
  have hc := costly he hg.hard (separate e (base s d) none (pin d) univ)
  refine ⟨hc,fun hf => hc.2.1 ?_⟩
  intro w t i hi
  have hs : ∀ q n, SkipProgram.read (relabel M (yes d ∘ out)) w q n = SkipProgram.read M w q n := by
    intro q n
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
      rw [SkipProgram.read,SkipProgram.read,ih]
      rfl
  unfold seen
  rw [hs]
  exact hf w t i hi

theorem load_unique {Y : Type} {t u : Fintype Y} {e : Y → V} {F : Finset V} {b : ℕ}
    (h : @Load V Y t e F b) : @Load V Y u e F b := by
  rwa [Subsingleton.elim u t]

theorem Panel.views (hg : Panel G side s l) (π : K → Bits (Site I 100) → V)
    (F : K → Finset V) (b r : K → ℕ)
    (he : ∀ j, Load (π j ∘ wire s) (F j) (b j))
    (hk : 40401 * (∑ j, b j * r j) < 2^level (Fintype.card I)) :
    Demands G s l (fun g j => Few (view (π j) g) (F j) (r j))
      (fun d j => π j (wire s d) ∈ F j) := by
  obtain ⟨_,_,hh⟩ := hg.graph
  obtain ⟨d,hd⟩ := hg.list.locality.decode hh addr_card (fun j => π j ∘ wire s) F b r (fun j => load_unique (he j)) hk
  apply hg.apply d
  intro x j hj
  rw [view_grid] at hj
  exact hd x j hj

theorem Panel.fixed (hg : Panel G side s l) (π : Bits (Site I 100) → V)
    (hp : Function.Injective (π ∘ wire s)) (F : K → Finset V)
    (hk : 40401 * Fintype.card K < 2^level (Fintype.card I)) :
    Demands G s l (fun g => Isolation.Success (view π g) F)
      (fun d j => π (wire s d) ∈ F j) := by
  obtain ⟨_,_,hh⟩ := hg.graph
  obtain ⟨d,hd⟩ := hg.list.locality.isolate hh addr_card (π ∘ wire s) hp F hk
  apply hg.apply d
  intro x j hj
  rw [view_grid] at hj
  exact hd x j hj

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
