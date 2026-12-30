import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsPaint
import Mettapedia.Combinatorics.WitnessRigidity.PortLineRelation

/-!
# Selecting an induced matching by its additive surplus
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap FiniteCoupling
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {side : I → Bool} {paint : I × I → SkipHosts.Dye} {k : ℕ}

omit [Fintype I] in
theorem moving_count (H : Finset (I × I)) (x : Bits I) :
    (moving H x).card = (H.filter (fun p => x p.1 = true ∧ x p.2 = true)).card := by
  apply card_bij (fun p _ => p.val)
  · exact fun p hp => mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  exact ⟨⟨p,hp⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

theorem moving_sum (G : I → I → Prop) (paint : I × I → SkipHosts.Dye) (x : Bits I) :
    ∑ c, (moving (palette G paint c) x).card = (conflicts G x).card := by
  simp_rw [moving_count]
  rw [painted]
  exact congrArg card (by ext; simp [conflicts])

def level (v : ℕ) := v/768000

theorem surplus (hd : ∀ i, (nb G i).card ≤ 100) (paint : I × I → SkipHosts.Dye)
    (hx : ¬ Allowed G x) :
    ∃ c, Large (level (Fintype.card I)) (palette G paint c).card
      (moving (palette G paint c) x).card := by
  by_contra hn
  have hh (c) : 512*(moving (palette G paint c) x).card ≤
      1536*(level (Fintype.card I)) + 3*(palette G paint c).card :=
    le_of_not_gt (fun h => hn ⟨c,h⟩)
  have he : ∑ c, (palette G paint c).card = (arcs G).card :=
    by simpa using painted G paint (fun _ => True)
  have hm := sum_le_sum (s := univ) (fun c _ => hh c)
  rw [← mul_sum,moving_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    he,show Fintype.card SkipHosts.Dye = 40401 from Fintype.card_fin _] at hm
  have hl := arc_limit hd
  unfold Allowed at hx
  unfold level at hm
  omega

variable {A : Type} {R : (I → Bits A) → Bits I → (I → Bits A) → Prop}

theorem Local.rich (hr : Local G R) (hg : Host G side paint k) (hx : ¬ Allowed G x) :
    ∃ c, Embeds R (column (palette G paint c)) (level (Fintype.card I)) x := by
  obtain ⟨c,hc⟩ := surplus hg.degree paint hx
  exact ⟨c,hr.matching hg.sym (fun i hii => hg.across i i hii rfl) (hg.classes c) hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
