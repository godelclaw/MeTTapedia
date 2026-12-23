import Mettapedia.Combinatorics.WitnessRigidity.SumFactorLaw
import Mettapedia.Combinatorics.WitnessRigidity.ChoicePeriod
import Mathlib.FieldTheory.Finite.Basic

/-!
# A ternary equivalence between additive contexts and maximal linear extensions

The existing observation has kernel K. An arbitrary reading of that
observation survives every further compatible additive context exactly
when it descends through every maximal admissible linear compression.
The two nonzero scalars being opposite is essential to the proof.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SumFactor
open scoped Classical Pointwise
open Choice Submodule
variable {G : Type*} [AddCommGroup G] [Module (ZMod 3) G] {A B : Set G}
  {K : Submodule (ZMod 3) G}

def forbidden (A B : Set G) : Set G := {z | ∃ x ∈ A, ∃ y ∈ B, x - y = z}

theorem disjoint_iff :
    Disjoint (K.mkQ '' A) (K.mkQ '' B) ↔ Safe (forbidden A B) K := by
  constructor
  · intro h z hz m
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have e : K.mkQ x = K.mkQ y := by
      rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker_mkQ]
      exact m
    exact Set.disjoint_left.mp h ⟨x,hx,e⟩ ⟨y,hy,rfl⟩
  · intro h
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact h _ ⟨x,hx,y,hy,rfl⟩ (by
      rw [← ker_mkQ K,LinearMap.mem_ker,map_sub,e,sub_self])

theorem blocked_iff (s : Safe (forbidden A B) K) (a b : G) :
    a - b ∈ blocked (forbidden A B) K ↔
      protectedPair (K.mkQ '' A) (K.mkQ '' B) (K.mkQ a) (K.mkQ b) := by
  constructor
  · intro h
    change ¬∀ z ∈ forbidden A B, z ∉ K ⊔ ZMod 3 ∙ (a - b) at h
    push Not at h
    obtain ⟨z,⟨x,hx,y,hy,rfl⟩,m⟩ := h
    obtain ⟨k,hk,v,hv,e⟩ := Submodule.mem_sup.mp m
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have z : K.mkQ k = 0 := by rwa [← LinearMap.mem_ker,ker_mkQ]
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    rw [← map_sub,← e,map_add,z,zero_add,map_smul,map_sub]
    rcases (by decide : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1) t with rfl|rfl|rfl
    · simp at e
      exact False.elim (s _ ⟨x,hx,y,hy,rfl⟩ (e ▸ hk))
    · exact .inl (one_smul _ _)
    · exact .inr (by rw [neg_one_smul,neg_sub])
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,e⟩ h
    apply h _ ⟨x,hx,y,hy,rfl⟩
    have lift (z : G) (hz : z ∈ (ZMod 3 ∙ (a-b) : Submodule (ZMod 3) G))
        (f : K.mkQ x - K.mkQ y = K.mkQ z) : x - y ∈ K ⊔ ZMod 3 ∙ (a-b) := by
      have m : x - y - z ∈ K := by
        rw [← ker_mkQ K,LinearMap.mem_ker,map_sub,map_sub,f,sub_self]
      exact Submodule.mem_sup.mpr ⟨_,m,z,hz,sub_add_cancel _ _⟩
    rcases e with e|e
    · exact lift _ (Submodule.mem_span_singleton_self _) (by rwa [map_sub])
    · exact lift _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
        (by rwa [map_neg,map_sub,neg_sub])

theorem maximal_iff (s : Safe (forbidden A B) K) {R : Type*} (r : (G ⧸ K) → R) :
    reads (K.mkQ '' A) (K.mkQ '' B) r ↔
      ∀ M ∈ extensions (Safe (forbidden A B)) K,
        ∀ a ∈ A, ∀ b ∈ A, a - b ∈ M → r (K.mkQ a) = r (K.mkQ b) := by
  rw [reads_iff (disjoint_iff.mpr s)]
  constructor
  · intro h M hm a ha b hb m
    by_contra n
    exact (unblocked.mpr ⟨M,hm,m⟩) ((blocked_iff s _ _).mpr
      (h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n))
  · rintro h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n
    apply (blocked_iff s a b).mp
    by_contra q
    obtain ⟨M,hm,m⟩ := unblocked.mp q
    exact n (h M hm a ha b hb m)

theorem maximal_covered (h : Maximal (Safe (forbidden A B)) K) :
    covered (K.mkQ '' A) (K.mkQ '' B) := by
  rw [covered_iff (disjoint_iff.mpr h.1),maximal_iff h.1]
  intro M hm a _ b _ m
  change K.mkQ a = K.mkQ b
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker_mkQ]
  exact h.2 hm.1.1 hm.2 m

end Mettapedia.Combinatorics.WitnessRigidity.SumFactor
