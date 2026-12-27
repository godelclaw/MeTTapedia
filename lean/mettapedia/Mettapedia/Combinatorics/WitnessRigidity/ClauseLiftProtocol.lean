import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftCut

/-!
# An explicit nine-bit protocol using only private Boolean tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

def complete (a : U) (p : Pair) : U :=
  if even (a ^^^ pack p false) then pack p false else pack p true

theorem recover : ∀ a z : U, even (a ^^^ z) = true → complete a (high z) = z := by
  decide +kernel

/-- Bob chooses the violated endpoint and sends two bits of its selected
values. The odd equation at the chosen vertex supplies the last value. -/
def finish (h : U) (u : E) (s : Bool) : Protocol :=
  bob (fun y => bad h (first s true) (read u y)) fun a =>
    let v := first s a
    let bits := fun y => high (view v (read u y)).1
    bob (fun y => (bits y).1) fun b =>
    bob (fun y => (bits y).2) fun c =>
    .leaf (v,(view v u).1,complete (move v h) (b,c))

def choose (h : U) (c : Cut) : Protocol :=
  bob (fun y => side h (read (fill c false false) y)) fun s =>
    alice (inner s) fun b => finish h (fill c s b) s

def protocol (h : U) : Protocol :=
  alice (fun x => (cut x).1.1) fun a =>
  alice (fun x => (cut x).1.2) fun b =>
  alice (fun x => (cut x).2.1) fun c =>
  alice (fun x => (cut x).2.2) fun d =>
  choose h ((a,b),(c,d))

theorem depth (h : U) : (protocol h).depth = 9 := by
  have e (u s) : (finish h u s).depth = 3 :=
    bdepth _ _ fun _ => bdepth _ _ fun _ => bdepth _ _ fun _ => rfl
  have f (c) : (choose h c).depth = 5 :=
    bdepth _ _ fun s => adepth _ _ fun b => e (fill c s b) s
  exact adepth _ _ fun _ => adepth _ _ fun _ => adepth _ _ fun _ => adepth _ _ fun _ => f _

theorem answer (h : U) (x : E) (y : Column) (s : Bool)
    (hs : s = side h (read x y)) :
    Legal h ((finish h (fill (cut x) s (inner s x)) s).output x y) x y := by
  let a := bad h (first s true) (read x y)
  have e : bad h (first s true) (read (fill (cut x) s (inner s x)) y) = a := by
    unfold bad a
    rw [selected]
    rfl
  have ok : bad h (first s a) (read x y) = true := by
    unfold a
    rw [hs]
    exact endpoint h _
  unfold finish
  rw [bout,e]
  dsimp only
  rw [bout,bout,Tree.output,star,selected,recover _ _ ok]
  exact ⟨rfl,rfl,ok⟩

theorem correct (h : U) : Correct h (protocol h) := by
  intro x y
  unfold protocol
  rw [aout,aout,aout,aout]
  change Legal h ((choose h (cut x)).output x y) x y
  unfold choose
  rw [bout,aout]
  exact answer h x y _ (signal h x y)

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
