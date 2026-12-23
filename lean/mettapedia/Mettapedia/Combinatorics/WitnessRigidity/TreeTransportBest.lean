import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportLayers

/-!
# Exchange optimality and simultaneous transport for arbitrary families
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X I : Type*} [Fintype X] {d : X → X → ℝ} {p q : X → ℝ} {π : X × X → ℝ}

theorem cost_sum (π : X × X → ℝ) (s : Finset I) (w : I → ℝ) (c : I → X → X → ℝ) :
    cost π (fun x y => ∑ i ∈ s, w i * c i x y) = ∑ i ∈ s, w i * cost π (c i) := by
  simp only [cost,mean,Function.uncurry,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => mul_left_comm _ _ _

theorem cost_layer (π : X × X → ℝ) (r : X) (t : ℝ) :
    cost π (layer d r t) = ∑ s ∈ classes d r t, cost π (split s s) := by
  unfold layer
  simpa only [one_mul] using
    cost_sum π (classes d r t) (fun _ => 1) (fun s => split s s)

theorem Stable.best_layer (hs : Stable π d) (hj : Joint p q π) (h : Four d) (r : X) (t : ℝ) :
    Best p q π (layer d r t) := by
  intro ρ hρ
  rw [cost_layer,cost_layer]
  apply sum_le_sum
  intro s hm
  obtain ⟨z,_,rfl⟩ := mem_image.mp hm
  exact (h.Stable_ball hs r z t).best_split hj ρ hρ

theorem Stable.best (hs : Stable π d) (hj : Joint p q π) (h : Four d) :
    Best p q π d := by
  intro ρ hρ
  cases isEmpty_or_nonempty X with
  | inl he => simp [cost,mean]
  | inr hn =>
    obtain ⟨r⟩ := hn
    obtain ⟨w,hw,he⟩ := h.decomposition r
    have hc (μ : X × X → ℝ) :
        cost μ d = ∑ t ∈ levels d r, w t * cost μ (layer d r t) := by
      rw [← cost_sum]
      simp_rw [he]
    rw [hc π,hc ρ]
    exact sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (hs.best_layer hj h r t ρ hρ) (hw t ht)

theorem best_iff (hj : Joint p q π) (h : Four d) :
    Best p q π d ↔ Stable π d :=
  ⟨fun hb => hb.stable hj,fun hs => hs.best hj h⟩

variable {f : I → X → X → ℝ}

theorem universal_iff (hf : ∀ i, Four (f i)) : Universal f ↔ Coherent f := by
  refine ⟨Universal.coherent,?_⟩
  intro hc p q hp hq
  obtain ⟨π,hπ,hs⟩ := hc.stable hp hq
  exact ⟨π,hπ,fun i => (hs i).best hπ (hf i)⟩

theorem universal_four (hf : ∀ i, Four (f i)) :
    Universal f ↔ ∀ i j, Four (f i + f j) := by
  rw [universal_iff hf]
  exact forall_congr' fun i => forall_congr' fun j =>
    (four_add_iff (hf i) (hf j)).symm

theorem universal_pairs (hf : ∀ i, Four (f i)) :
    Universal f ↔ ∀ x u y v, Common f (pair x u) (pair y v) :=
  ⟨fun h x u y v => h _ _ (pair_law x u) (pair_law y v),
    fun h => (universal_iff hf).mpr (coherent_of_pairs h)⟩


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
