import Mettapedia.Combinatorics.WitnessRigidity.CrossReadOrient

/-!
# Multiplying conditional prices for an oriented matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable {J : Type*} {u v : J → I} {m : Bits I → ℝ} {t : ℝ}

structure Matching (edge : I → I → Prop) (L : Reader I A) (R : Reader I B)
    (a : A) (b : B) (u v : J → I) : Prop where
  separate : Pairs u v
  left : ∀ j, u j ∈ L.reads a
  right : ∀ j, v j ∈ R.reads b
  arcs : ∀ j, edge (u j) (v j)

def test (L : Reader I A) (R : Reader I B) (E : A → B → Prop) (p : Bits I → A)
    (s : Bits I → B) (w : Bits I → ℝ) (x : Bits I) (u v : J → I) (j : J) :=
  zeroTest (side L R E p s w x (u j)) (u j) (v j)

theorem Matching.skip (h : Matching edge L R a b u v)
    (j : J) (he : ∀ i, i ≠ u j → i ≠ v j → y i = z i) : SameGap L R a b y z :=
  fun i hl hr => he i (fun hh => hl (hh ▸ h.left j)) (fun hh => hr (hh ▸ h.right j))

theorem Matching.elsewhere (h : Matching edge L R (p x) (s x) u v)
    (j : J) {S : Finset J} (hj : j ∉ S) :
    Away (u j) (v j) (fun y => ∏ k ∈ S, test L R E p s w x u v k y) := by
  intro y z he
  refine prod_congr rfl fun k hk => ?_
  have hn : k ≠ j := by rintro rfl; contradiction
  have hl := he _ (h.separate.1.ne hn) (h.separate.2.2 k j)
  have hr := he _ (Ne.symm (h.separate.2.2 j k)) (h.separate.2.1.ne hn)
  have hh : side L R E p s w x (u k) y ↔ side L R E p s w x (u k) z :=
    Choice.fixed (h.skip j he)
  simp only [test,zeroTest,hh,Quiet,hl,hr]

theorem Matching.cost [Fintype I] (h : Matching edge L R (p x) (s x) u v)
    (hm : Distribution m) (ht : 0 ≤ t) (E : A → B → Prop) (w : Bits I → ℝ)
    (hf : ∀ j, Chance m (u j) (v j) t ∧ Chance m (v j) (u j) t)
    (S : Finset J) :
    (∑ y, m y * ∏ j ∈ S, test L R E p s w x u v j y) ≤ t ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [hm.total]
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj,pow_succ']
    simp_rw [prod_insert hj]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih ht)
    apply (hf j).1.selected (hf j).2 _ _ (h.elsewhere j hj)
    · exact fun _ _ he => Choice.fixed (h.skip j he)
    · exact fun _ => prod_nonneg fun _ _ => zero_pos _ _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
