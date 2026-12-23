import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportLayers
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportCycle
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportList

/-!
# What an allowed matching tells us about its two marginals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
variable {n : ℕ} {a : Fin n → X} {b : Fin n → Y}
def matching (a : Fin n → X) (b : Fin n → Y) := uniform (labels (fun i => (a i,b i)))

theorem tally_labels {T : Type*} (a : Fin n → T) (ha : Function.Injective a) :
    tally a = mark (labels a) := tally_inj _ ha

theorem member {T : Type*} {a : Fin n → T} {x : T} (h : x ∈ labels a) : ∃ i, a i = x := by
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact ⟨i,hi⟩

theorem matched (ha : Function.Injective a) (hb : Function.Injective b) :
    Joint (uniform (labels a)) (uniform (labels b)) (matching a b) := by
  have hc : Function.Injective (fun i => (a i,b i)) :=
    fun i j he => ha (congrArg Prod.fst he)
  have hh := scale (tally_joint a b) (a := (n:ℝ)⁻¹) (by positivity)
  rw [tally_labels _ ha,tally_labels _ hb,tally_labels _ hc] at hh
  simpa only [matching,uniform,label_card ha,label_card hb,label_card hc] using hh

theorem match_masses {π : X × Y → ℝ} (ha : Function.Injective a) (hb : Function.Injective b)
    (hj : Joint p q π) (hs : Uses (matching a b) π) (i : Fin n) : p (a i) = q (b i) := by
  rw [← hj.row,← hj.col,sum_eq_single (b i),sum_eq_single (a i)]
  · rintro x _ hx
    apply hs
    have hh : (x,b i) ∉ labels (fun j => (a j,b j)) := by
      intro h
      obtain ⟨j,he⟩ := member h
      have hji := hb (show b j = b i from congrArg Prod.snd he)
      subst j
      exact hx (congrArg Prod.fst he.symm)
    simp [matching,uniform,mark,hh]
  · simp
  · intro y _ hy
    apply hs
    have hh : (a i,y) ∉ labels (fun j => (a j,b j)) := by
      intro h
      obtain ⟨j,he⟩ := member h
      have hji := ha (show a j = a i from congrArg Prod.fst he)
      subst j
      exact hy (congrArg Prod.snd he.symm)
    simp [matching,uniform,mark,hh]
  · simp

theorem uniform_of_constant (hp : Law p) (ha : Function.Injective a) (hn : 0 < n)
    (hs : Uses (uniform (labels a)) p) (he : ∀ i j, p (a i) = p (a j)) :
    p = uniform (labels a) := by
  have hz (x : X) (hx : x ∉ labels a) : p x = 0 := hs _ (by simp [uniform,mark,hx])
  funext x
  by_cases hx : x ∈ labels a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hh : ∑ x ∈ labels a, p x = 1 :=
      (sum_subset (subset_univ _) (fun x _ hx => hz x hx)).trans hp.total
    rw [labels,sum_image ha.injOn,sum_congr rfl (fun j _ => he j i)] at hh
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    have hm : (0:ℝ) < n := by positivity
    simp [uniform,mark,label_card ha,show a i ∈ labels a from mem_image_of_mem a (mem_univ i)]
    exact (mul_left_cancel₀ hm.ne' (hh.trans (mul_inv_cancel₀ hm.ne').symm))
  simp [hz x hx,uniform,mark,hx]

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
