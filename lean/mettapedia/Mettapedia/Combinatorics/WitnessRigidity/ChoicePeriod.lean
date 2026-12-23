import Mettapedia.Combinatorics.WitnessRigidity.ChoiceCompletion
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Zorn

/-!
# A canonical state for future linear identifications

A set D of forbidden differences specifies the observer. No closure
hypothesis is needed on D. The one-direction test automatically takes
all nonzero scalar multiples into account.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {D : Set V} {K L : Submodule F V}

def Safe (D : Set V) (K : Submodule F V) := ∀ v ∈ D, v ∉ K

theorem down (D : Set V) ⦃K L : Submodule F V⦄ (e : K ≤ L) (h : Safe D L) :
    Safe D K := fun v d m => h v d (e m)

/-- The directions that cannot be added to the current kernel. -/
def blocked (D : Set V) (K : Submodule F V) : Set V :=
  {v | ¬ Safe D (K ⊔ F ∙ v)}

/-- The intersection of all maximal completions, with empty intersection top. -/
def close (D : Set V) (K : Submodule F V) : Submodule F V :=
  sInf (extensions (Safe D) K)

theorem mem_close {x : V} :
    x ∈ close D K ↔ ∀ M ∈ extensions (Safe D) K, x ∈ M := mem_sInf

theorem le_close (D : Set V) (K : Submodule F V) : K ≤ close D K :=
  le_sInf fun _ h => h.2

theorem close_mono (D : Set V) : Monotone (close D : Submodule F V → _) :=
  fun _ _ h => sInf_le_sInf (extend_anti _ h)

theorem extend_close (D : Set V) (K : Submodule F V) :
    extensions (Safe D) (close D K) = extensions (Safe D) K :=
  Set.Subset.antisymm (extend_anti _ (le_close D K))
    fun _ h => ⟨h.1,sInf_le h⟩

theorem close_sup (D : Set V) (K L : Submodule F V) :
    close D (close D K ⊔ close D L) = close D (K ⊔ L) := by
  unfold close
  rw [extend_sup,extend_sup]
  change sInf (extensions (Safe D) (close D K) ∩ extensions (Safe D) (close D L)) = _
  rw [extend_close,extend_close]

/-- Safety is preserved by directed unions, so even infinite-dimensional
feature spaces have enough maximal safe subspaces. -/
instance safeExtensions (D : Set V) : HasExtensions (Safe D : Submodule F V → Prop) where
  extend {A} h := by
    obtain ⟨M,le,m⟩ := zorn_le_nonempty₀ {K : Submodule F V | Safe D K} (by
      intro c sub chain y hy
      refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
      intro d hd dm
      obtain ⟨L,hl,inL⟩ := (mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp dm
      exact sub hl d hd inL) A h
    exact ⟨M,m,le⟩

theorem greatest (D : Set V) (K L : Submodule F V) :
    L ≤ close D K ↔ ∀ C, Safe D (K ⊔ C) → Safe D (L ⊔ C) := by
  rw [← subset_iff (down D)]
  exact ⟨fun h _ m => ⟨m.1,h.trans (sInf_le m)⟩,
    fun h => le_sInf fun _ m => (h m).2⟩

theorem canonical :
    close D K = close D L ↔ ∀ C, Safe D (K ⊔ C) ↔ Safe D (L ⊔ C) := by
  rw [← equal_iff (down D)]
  constructor
  · intro h
    rw [← extend_close D K,← extend_close D L,h]
  · exact fun h => congrArg sInf h

theorem safe_close : Safe D (close D K) ↔ Safe D K := by
  rw [← extend_iff (ok := Safe D) (a := close D K) (down D),extend_close,extend_iff (down D)]

theorem unblocked {x : V} :
    x ∉ blocked D K ↔ ∃ M ∈ extensions (Safe D) K, x ∈ M := by
  change ¬¬ Safe D (K ⊔ F ∙ x) ↔ _
  rw [not_not,← extend_iff (ok := Safe D) (a := K ⊔ F ∙ x) (down D)]
  simp only [Set.Nonempty, extensions, Set.mem_ofPred_eq, sup_le_iff, span_singleton_le_iff_mem]
  simp [and_assoc]

/-- A direction belongs to the canonical kernel iff translation by it
preserves the set of blocked directions. -/
theorem period {v : V} :
    v ∈ close D K ↔ ∀ x, x ∈ blocked D K ↔ x + v ∈ blocked D K := by
  constructor
  · intro h x
    rw [← not_iff_not, unblocked, unblocked]
    constructor
    · rintro ⟨M,m,hx⟩
      exact ⟨M,m,M.add_mem hx (mem_close.mp h M m)⟩
    · rintro ⟨M,m,hx⟩
      exact ⟨M,m,by simpa using M.sub_mem hx (mem_close.mp h M m)⟩
  · intro h
    apply mem_close.mpr
    rintro M ⟨maximal,le⟩
    have extn : M ∈ extensions (Safe D) K := ⟨maximal,le⟩
    have ok : Safe D (M ⊔ F ∙ v) := by
      intro d hd dm
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp dm
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
      by_cases ha : a = 0
      · subst a
        exact maximal.1 _ hd (by simpa)
      have good : a⁻¹ • x ∉ blocked D K :=
        unblocked.mpr ⟨M,extn,M.smul_mem _ hx⟩
      obtain ⟨N,n,hn⟩ := unblocked.mp (mt (h _).mpr good)
      exact n.1.1 _ hd (by simpa [smul_add,smul_inv_smul₀ ha] using N.smul_mem a hn)
    exact (maximal.2 ok le_sup_left) (mem_sup_right (mem_span_singleton_self v))

theorem same_blocked :
    close D K = close D L ↔ blocked D K = blocked D L := by
  constructor
  · intro h
    exact Set.ext fun x => not_congr (canonical.mp h _)
  · intro h
    ext x
    rw [period,period,h]

end Mettapedia.Combinatorics.WitnessRigidity.Choice
