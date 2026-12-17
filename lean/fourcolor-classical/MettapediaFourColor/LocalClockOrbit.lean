import MettapediaFourColor.LocalClockLap
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
Any finite nonterminal pentagonal clock has an orbit of at least
twenty individual exchanges. Even if no graph colouring is at hand
the test for a return uses only the deterministic component operation.
-/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

theorem tick_injective (G : SimpleGraph V) (R : V → V → V) (i j k l m : V) :
    Function.Injective (tick G R i j k l m) := by
  intro d e h
  have t (x y) : (d x y).1 = (e x y).1 := congrArg Prod.snd (congrFun (congrFun h x) y)
  have f (S : V → V → Prop) : Closed G R d S ↔ Closed G R e S := by
    exact ⟨fun p => ⟨p.glue,fun u v g a b =>
      p.step g ((t _ _).trans a) ((t _ _).trans b)⟩,
      fun p => ⟨p.glue,fun u v g a b =>
        p.step g ((t _ _).symm.trans a) ((t _ _).symm.trans b)⟩⟩
  funext x y
  have a := congrArg Prod.fst (congrFun (congrFun h x) y)
  simp only [tick,island,f] at a
  exact Prod.ext (t x y) (add_right_cancel a)

theorem travel_injective (G : SimpleGraph V) (R : V → V → V) (n : ℕ) (i j k l m : V) :
    Function.Injective (travel G R n i j k l m) := by
  induction n generalizing i j k l m with
  | zero => intro a b h; exact h
  | succ n ih =>
    exact (ih l m i j k).comp (tick_injective G R i j k l m)

structure Orbit (G : SimpleGraph V) (R : V → V → V)
    (i j k l m : V) (d : V → V → Ink) : Prop where
  valid : ∀ n : ℕ, Paint G R i j k l m ((lap G R i j k l m)^[n] d)
  periodic : ∃ n : ℕ, 0 < n ∧ (lap G R i j k l m)^[n] d = d
  long : ∀ n : ℕ, 0 < n → (lap G R i j k l m)^[n] d = d → n % 2 = 0 ∧ 4 ≤ n

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem orbit (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) (b : Paint G (around D) i j k l m d) :
    Orbit G (around D) i j k l m d := by
  let L := lap G (around D) i j k l m
  have ok (n : ℕ) : Paint G (around D) i j k l m (L^[n] d) := by
    induction n with
    | zero => exact b
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact lap_paint D sphere g nt p ih
  have inj : Function.Injective L := travel_injective G _ 5 i j k l m
  refine ⟨ok,inj.mem_periodicPts d,?_⟩
  intro n pos eq
  have even : n % 2 = 0 := by
    let read := probe (around D) m i
    have e (k : ℕ) :
        (if k % 2 = 0 then read (L^[k] d) = read d
          else read (L^[k] d) + read d = 3) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have t : read (L (L^[k] d)) + read (L^[k] d) = 3 :=
          alternate D sphere g nt p (ok k)
        split at ih <;> split <;> omega
    specialize e n
    change L^[n] d = d at eq
    rw [eq] at e
    split at e <;> omega
  refine ⟨even,?_⟩
  by_contra lt
  have a : n = 2 := by omega
  subst n
  obtain ⟨x,y,_,_,z⟩ := no_ten D sphere g nt p b
  exact z (congrFun (congrFun eq x) y)

include sphere in
theorem supply (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) {f : Sym2 V → Ink} (a : Single G l m f) :
    ∃ d, Orbit G (around D) i j k l m d := by
  obtain ⟨d,b⟩ := start D sphere g p a nt
  exact ⟨d,orbit D sphere g nt p b⟩

end
end FourColor.Augment.Local.Clock
