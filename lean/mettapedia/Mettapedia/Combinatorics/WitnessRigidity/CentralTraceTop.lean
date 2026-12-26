import Mettapedia.Combinatorics.WitnessRigidity.CentralTracePadding

/-!
# Projection onto words without a central letter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem collect_top (f : Word (Option E) n → R) (u : Word E n) :
    collect f (List.ofFn u) = f (some ∘ u) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Word (Option E) 0) = some ∘ u := Subsingleton.elim _ _
    simp [collect,e]
  | succ n ih =>
    rw [List.ofFn_succ,collect,collect_long _ _ (by simp)]
    simp only [zero_add,ih,Function.comp_apply]
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp [PrefixRank.cons]

def top (f : List E → R) (n : ℕ) (u : Word E n) := f (List.ofFn u)

theorem projection {f : List E → R} (p : Traces n f s) :
    Produces (top f n) s := by
  obtain ⟨g,hg,rfl⟩ := p
  have e : top (collect g) n = fun u => g (some ∘ u) := funext (collect_top g)
  rw [e]
  exact relabel hg some

def word (u : List E) (h : u.length = n) : Word E n :=
  fun i => u.get (i.cast h.symm)

theorem as_list (u : List E) (e : u.length = n) : List.ofFn (word u e) = u := by
  subst n
  exact List.ofFn_get _

def homogeneous (g : Word E n → R) (u : List E) :=
  if h : u.length = n then g (word u h) else 0

theorem top_homogeneous (g : Word E n → R) : top (homogeneous g) n = g := by
  funext u
  unfold top homogeneous
  simp only [List.length_ofFn,↓reduceDIte]
  apply congrArg g
  funext i
  simp [word]

theorem projected_bound {g : Word E n → R} (p : Traces n (homogeneous g) s) :
    Realizes g s := top_homogeneous g ▸ square (projection p)

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
