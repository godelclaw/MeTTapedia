import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLargePrimes

/-!
# Covering all noncoprime pairs of an interval rectangle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

def rectangles (s : Finset ℕ) (B Y r : ℕ) :=
  ((Ioc r Y).filter Nat.Prime).biUnion fun p => divs s p ×ˢ divs (Ioc (B-Y) B) p

theorem cover {T : Finset ℕ} (ht : T ⊆ Ioc (B-Y) B)
    (h : ∀ i ∈ kept r.primesLE (A-W) A, ∀ j ∈ T, ¬i.Coprime j) :
    kept r.primesLE (A-W) A ×ˢ T ⊆
      rectangles (kept r.primesLE (A-W) A) B Y r ∪ block (kept r.primesLE (A-W) A) B Y := by
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (h i hi j hj)
  obtain ⟨hl,hu⟩ := mem_filter.mp hi
  have hn := Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have hv : r < p := lt_of_not_ge (fun hh => hu p (Nat.mem_primesLE.mpr ⟨hh,hp⟩) ha)
  have he : j ∈ divs (Ioc (B-Y) B) p := mem_filter.mpr ⟨ht hj,hb⟩
  apply mem_union.mpr
  rcases le_or_gt p Y with hh|hh
  · exact .inl (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv,hh⟩,hp⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hi,ha⟩,he⟩⟩)
  have hs : p ∈ i.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,ha,hn.ne'⟩
  exact .inr (mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨mem_singleton_self _,
    mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hs,hh⟩,he⟩⟩⟩)

theorem rectangle_bound (ha : W ≤ A) (hb : Y ≤ B) (hr : 0 < r) (hy : Y ≤ 2^m) :
    ((rectangles (kept r.primesLE (A-W) A) B Y r).card:ℝ) ≤
      density r.primesLE * W * (2*Y) * (1/(r:ℝ)) + error r.primesLE * (2*Y) * (m+1) := by
  refine le_trans ?_ (middle ha hb hr hy)
  unfold rectangles
  norm_cast
  exact card_biUnion_le.trans (le_of_eq (sum_congr rfl fun _ _ => card_product _ _))

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
