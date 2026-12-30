import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerObservation

/-!
# Recording a reserve shared by the observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

/-- Adjoin a common set of observed coordinates. The pass tests are unchanged. -/
def pad (d : B → Block I) (S : Finset I) (k : B) : Block I where
  reads x := (d k).reads x ∪ S
  accepts := (d k).accepts
  fixed x y h := by dsimp only; rw [(d k).fixed x y fun _ hi => h _ (mem_union_left _ hi)]
  pass x y h := (d k).pass x y fun _ hi => h _ (mem_union_left _ hi)

/-- On a selected history the original readers leave S untouched and
observe every unreserved site whose contribution cannot be repaired. -/
structure Selected (d : B → Block I) (v : I → V) (s : V) (S : Finset I)
    (x : Bits I) : Prop where
  valid : cell v s x
  silent : ∀ i ∈ S, Skip d x i
  covered : ∀ i ∉ S, ¬ FreeAt v S i → Read d x i

theorem Selected.out (hx : Selected d v s S x) (hi : i ∈ (d a).reads x) : i ∉ S :=
  fun h => hx.silent _ h _ hi

omit [Fintype I] in
theorem single_out (hi : single (pad d S) a c x i) : i ∉ S :=
  fun h => hi.elim (fun h' => h' (mem_union_right _ h)) (fun h' => h' (mem_union_right _ h))

omit [Fintype I] in
theorem single_of (hi : single (pad d S) a c x i) : single d a c x i :=
  hi.imp (fun h' h => h' (mem_union_left _ h)) (fun h' h => h' (mem_union_left _ h))

omit [Fintype I] in
theorem varies_of (hp : Varies (pad d S) a x p) : Varies d a x p :=
  fun _ hk _ hi => hp _ hk _ (mem_union_left _ hi)

omit [Fintype I] in
theorem varies_on (hp : Varies (pad d S) a x p) (hn : c ≠ a) : Agrees x p S :=
  fun _ hi => hp _ hn _ (mem_union_right _ hi)


end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
